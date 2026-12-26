//! Reproductor de videos por enlace en otro proceso.
//!
//! En Linux es `readyshow-video`, que se incrusta en la ventana de proyección con WebKitGTK.
//! Si falta, y en Windows sin WebView2, es un navegador a pantalla completa sobre ella.
use crate::video_web::{Estado, Orden};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

#[derive(Default)]
struct Compartido {
    estado: Estado,
    ordenes: Vec<String>,
    /// Última petición de la página: hasta la primera, el navegador sigue abriendo.
    visto: Option<Instant>,
}

pub struct Reproductor {
    proceso: Child,
    servidor: Arc<tiny_http::Server>,
    compartido: Arc<Mutex<Compartido>>,
    abierto: Instant,
    /// Dibuja dentro de la ventana de proyección, no encima.
    pub incrustado: bool,
}

/// Abre `readyshow-video` dentro de la ventana indicada. `None` si no está o le falta WebKitGTK.
#[cfg_attr(not(target_os = "linux"), allow(dead_code))]
fn incrustar(ventana: u64, url: &str, (ancho, alto): (u32, u32), carpeta: &Path) -> Option<Child> {
    let programa = std::env::current_exe()
        .ok()?
        .parent()?
        .join("readyshow-video");
    let mut orden = Command::new(programa);
    orden
        .args([ventana.to_string().as_str(), url])
        .args([ancho.to_string(), alto.to_string()])
        .arg(carpeta.join("reproductor_web"))
        .env("GDK_BACKEND", "x11")
        .env("GDK_SCALE", "1")
        .stdin(Stdio::null())
        .stdout(Stdio::null());
    // Con el controlador de NVIDIA, WebKitGTK puede quedar en blanco si usa DMA-BUF.
    if Path::new("/proc/driver/nvidia").exists() {
        orden.env("WEBKIT_DISABLE_DMABUF_RENDERER", "1");
    }
    let mut proceso = orden.spawn().ok()?;
    // Sin sus librerías termina enseguida: hay que saberlo para usar el navegador.
    for _ in 0..8 {
        std::thread::sleep(Duration::from_millis(50));
        if !matches!(proceso.try_wait(), Ok(None)) {
            return None;
        }
    }
    Some(proceso)
}

struct Navegador {
    programa: PathBuf,
    previos: Vec<String>,
    /// Carpeta propia donde este navegador puede escribir.
    perfil: PathBuf,
    firefox: bool,
}

impl Navegador {
    fn nuevo(programa: impl Into<PathBuf>, perfil: PathBuf, firefox: bool) -> Self {
        Self {
            programa: programa.into(),
            previos: Vec::new(),
            perfil,
            firefox,
        }
    }

    fn orden(&self, url: &str, (x, y, ancho, alto): (i32, i32, u32, u32)) -> Command {
        let mut orden = Command::new(&self.programa);
        orden.args(&self.previos);
        if self.firefox {
            if let Err(error) = preparar_perfil_firefox(&self.perfil, (x, y, ancho, alto)) {
                eprintln!("No se pudo preparar el perfil de Firefox: {error}");
            }
            orden
                .args(["--new-instance", "--profile"])
                .arg(&self.perfil)
                .args(["--kiosk", url])
                // En Wayland las ventanas no pueden elegir pantalla; con XWayland sí.
                .env("MOZ_ENABLE_WAYLAND", "0");
        } else {
            orden
                .arg(format!("--app={url}"))
                // Un perfil propio: sin él, un navegador ya abierto ignora el resto.
                .arg(format!("--user-data-dir={}", self.perfil.display()))
                .args([
                    "--no-first-run",
                    "--no-default-browser-check",
                    "--disable-features=Translate,msEdgeSidebarV2",
                    "--autoplay-policy=no-user-gesture-required",
                    "--start-fullscreen",
                ])
                .args(cfg!(target_os = "linux").then_some("--ozone-platform=x11"))
                .arg(format!("--window-position={x},{y}"))
                .arg(format!("--window-size={ancho},{alto}"));
        }
        orden
    }
}

/// Firefox no recibe estas opciones al abrirlo: se dejan escritas en su perfil.
fn preparar_perfil_firefox(
    perfil: &Path,
    (x, y, ancho, alto): (i32, i32, u32, u32),
) -> std::io::Result<()> {
    std::fs::create_dir_all(perfil)?;
    std::fs::write(
        perfil.join("user.js"),
        r#"user_pref("media.autoplay.default", 0);
user_pref("media.autoplay.blocking_policy", 0);
user_pref("dom.allow_scripts_to_close_windows", true);
user_pref("browser.shell.checkDefaultBrowser", false);
user_pref("browser.aboutwelcome.enabled", false);
user_pref("browser.startup.homepage_override.mstone", "ignore");
user_pref("browser.sessionstore.resume_from_crash", false);
user_pref("browser.sessionstore.max_resumed_crashes", -1);
user_pref("toolkit.startup.max_resumed_crashes", -1);
user_pref("datareporting.policy.dataSubmissionEnabled", false);
user_pref("termsofuse.bypassNotification", true);
user_pref("browser.preonboarding.enabled", false);
user_pref("full-screen-api.warning.timeout", 0);
"#,
    )?;
    // La pantalla completa se abre en el monitor donde estuvo la ventana por última vez.
    let ventana = serde_json::json!({
        "chrome://browser/content/browser.xhtml": {
            "main-window": {
                "screenX": x.to_string(), "screenY": y.to_string(),
                "width": ancho.to_string(), "height": alto.to_string(),
                "sizemode": "normal",
            }
        }
    });
    std::fs::write(perfil.join("xulstore.json"), ventana.to_string())
}

/// Navegadores que aceptan una ventana sin marco y reproducir con sonido sin un clic.
fn navegadores(carpeta: &Path) -> Vec<Navegador> {
    let perfil = carpeta.join("reproductor_navegador");
    let perfil_firefox = carpeta.join("reproductor_firefox");
    if cfg!(windows) {
        let mut lista = Vec::new();
        for variable in ["ProgramFiles(x86)", "ProgramFiles", "LOCALAPPDATA"] {
            if let Some(base) = std::env::var_os(variable).map(PathBuf::from) {
                for ruta in [
                    r"Microsoft\Edge\Application\msedge.exe",
                    r"Google\Chrome\Application\chrome.exe",
                ] {
                    lista.push(Navegador::nuevo(base.join(ruta), perfil.clone(), false));
                }
                let firefox = base.join(r"Mozilla Firefox\firefox.exe");
                lista.push(Navegador::nuevo(firefox, perfil_firefox.clone(), true));
            }
        }
        lista.retain(|n: &Navegador| n.programa.is_file());
        // Firefox es el último recurso también si está en otra carpeta.
        lista.sort_by_key(|n| n.firefox);
        return lista;
    }
    let casa = directories::BaseDirs::new().map(|d| d.home_dir().to_path_buf());
    // Un snap (el Firefox y el Chromium de Ubuntu) no puede escribir en carpetas ocultas.
    let perfil_de = |snap: &str, normal: &Path| match &casa {
        Some(casa) if Path::new("/snap").join(snap).exists() => {
            casa.join("snap").join(snap).join("common/readyshow")
        }
        _ => normal.to_path_buf(),
    };
    let mut lista: Vec<_> = [
        "google-chrome",
        "google-chrome-stable",
        "chromium",
        "chromium-browser",
        "microsoft-edge",
        "microsoft-edge-stable",
        "brave-browser",
        "vivaldi",
    ]
    .into_iter()
    .map(|nombre| {
        let perfil = if nombre.starts_with("chromium") {
            perfil_de("chromium", &perfil)
        } else {
            perfil.clone()
        };
        Navegador::nuevo(nombre, perfil, false)
    })
    .collect();
    for nombre in ["firefox", "firefox-esr"] {
        lista.push(Navegador::nuevo(
            nombre,
            perfil_de("firefox", &perfil_firefox),
            true,
        ));
    }
    for (id, firefox) in [
        ("com.google.Chrome", false),
        ("org.chromium.Chromium", false),
        ("com.brave.Browser", false),
        ("org.mozilla.firefox", true),
    ] {
        let datos = casa.as_ref().map(|c| c.join(".var/app").join(id));
        if let Some(datos) = datos.filter(|d| d.is_dir()) {
            let mut navegador = Navegador::nuevo("flatpak", datos.join("data/readyshow"), firefox);
            navegador.previos = vec!["run".into(), "--die-with-parent".into(), id.into()];
            if firefox {
                // El entorno no pasa solo a la aplicación aislada.
                navegador
                    .previos
                    .insert(2, "--env=MOZ_ENABLE_WAYLAND=0".into());
            }
            lista.push(navegador);
        }
    }
    lista
}

fn atender(
    servidor: &tiny_http::Server,
    clave: &str,
    pagina: &str,
    compartido: &Mutex<Compartido>,
) {
    use std::io::Read;
    for mut peticion in servidor.incoming_requests() {
        let ruta = peticion.url().to_string();
        let respuesta = if ruta == format!("/{clave}/") {
            tiny_http::Response::from_string(pagina).with_header(
                "Content-Type: text/html; charset=utf-8"
                    .parse::<tiny_http::Header>()
                    .unwrap(),
            )
        } else if ruta == format!("/{clave}/estado")
            && *peticion.method() == tiny_http::Method::Post
        {
            let mut cuerpo = String::new();
            let _ = peticion
                .as_reader()
                .take(16 * 1024)
                .read_to_string(&mut cuerpo);
            let mut c = compartido.lock().unwrap();
            c.visto = Some(Instant::now());
            c.estado.recibir(&cuerpo);
            let ordenes = std::mem::take(&mut c.ordenes);
            tiny_http::Response::from_string(serde_json::json!(ordenes).to_string())
        } else {
            tiny_http::Response::from_string("").with_status_code(404)
        };
        let _ = peticion.respond(respuesta);
    }
}

impl Reproductor {
    pub fn abrir(
        carpeta: &Path,
        pagina: String,
        area: (i32, i32, u32, u32),
        ventana_x11: Option<u64>,
    ) -> Result<Self, String> {
        let fallo = |_| "No se pudo preparar el reproductor.".to_string();
        let servidor = Arc::new(tiny_http::Server::http("127.0.0.1:0").map_err(fallo)?);
        let puerto = servidor.server_addr().to_ip().map_or(0, |d| d.port());
        // Otra página abierta en el equipo no puede adivinar la dirección.
        let mut azar = [0u8; 16];
        getrandom::fill(&mut azar)
            .map_err(|_| "No se pudo preparar el reproductor.".to_string())?;
        let clave: String = azar.iter().map(|b| format!("{b:02x}")).collect();
        let compartido = Arc::new(Mutex::new(Compartido {
            estado: Estado {
                sonando: true,
                ..Default::default()
            },
            ..Default::default()
        }));

        let url = format!("http://127.0.0.1:{puerto}/{clave}/");
        let dentro = ventana_x11.and_then(|v| incrustar(v, &url, (area.2, area.3), carpeta));
        let incrustado = dentro.is_some();
        let proceso = dentro.map_or_else(|| Self::abrir_navegador(carpeta, &url, area), Ok)?;

        let (s, c) = (Arc::clone(&servidor), Arc::clone(&compartido));
        std::thread::spawn(move || atender(&s, &clave, &pagina, &c));
        Ok(Self {
            proceso,
            servidor,
            compartido,
            abierto: Instant::now(),
            incrustado,
        })
    }

    fn abrir_navegador(
        carpeta: &Path,
        url: &str,
        area: (i32, i32, u32, u32),
    ) -> Result<Child, String> {
        navegadores(carpeta)
            .into_iter()
            .find_map(|navegador| {
                navegador
                    .orden(url, area)
                    // El AppImage apunta a sus propias librerías; el navegador usa las suyas.
                    .env_remove("LD_LIBRARY_PATH")
                    .stdin(Stdio::null())
                    .stdout(Stdio::null())
                    .stderr(Stdio::null())
                    .spawn()
                    .ok()
            })
            .ok_or_else(|| {
                "Para los videos por enlace instala Firefox, Chrome, Chromium, Edge o Brave."
                    .to_string()
            })
    }

    pub fn estado(&mut self) -> Estado {
        let terminado = matches!(self.proceso.try_wait(), Ok(Some(_)));
        let mut c = self.compartido.lock().unwrap();
        // Un navegador puede seguir en otro proceso: cuenta que la página siga respondiendo.
        let sin_respuesta = c.visto.map_or_else(
            || self.abierto.elapsed() > Duration::from_secs(25),
            |visto| visto.elapsed() > Duration::from_secs(6),
        );
        if ((terminado && self.incrustado) || sin_respuesta) && c.estado.error.is_none() {
            c.estado.error = Some("navegador".to_string());
            c.estado.sonando = false;
        }
        c.estado.clone()
    }

    pub fn ordenar(&mut self, orden: &Orden) {
        let mut c = self.compartido.lock().unwrap();
        match orden {
            Orden::Reproducir => c.estado.sonando = true,
            Orden::Pausar => c.estado.sonando = false,
            _ => {}
        }
        c.ordenes.push(orden.script());
    }
}

impl Drop for Reproductor {
    fn drop(&mut self) {
        let _ = self.proceso.kill();
        let _ = self.proceso.wait();
        // Si el navegador dejó otro proceso, la página se cierra sola al perder el servidor.
        self.servidor.unblock();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_browser_opens_the_page_on_the_projector() {
        let carpeta = tempfile::tempdir().unwrap();
        let argumentos = |firefox| {
            Navegador::nuevo("navegador", carpeta.path().join("perfil"), firefox)
                .orden("http://127.0.0.1:9/x/", (1920, 0, 1280, 720))
                .get_args()
                .map(|a| a.to_string_lossy().into_owned())
                .collect::<Vec<_>>()
        };
        let chrome = argumentos(false);
        assert!(chrome.contains(&"--app=http://127.0.0.1:9/x/".to_string()));
        assert!(chrome.contains(&"--window-position=1920,0".to_string()));
        let firefox = argumentos(true);
        assert_eq!(
            firefox[firefox.len() - 2..],
            ["--kiosk", "http://127.0.0.1:9/x/"]
        );
        let leer = |n| std::fs::read_to_string(carpeta.path().join("perfil").join(n)).unwrap();
        assert!(leer("user.js").contains(r#""media.autoplay.default", 0"#));
        assert!(leer("xulstore.json").contains(r#""screenX":"1920""#));
    }
}
