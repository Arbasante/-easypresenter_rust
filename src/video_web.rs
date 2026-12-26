//! Videos por enlace (YouTube, Vimeo, TikTok) con el reproductor oficial de cada sitio,
//! sobre la pantalla de proyección. No se descarga el video.
use crate::video_navegador;
use reqwest::Url;
use std::cell::RefCell;
use std::path::Path;
use std::time::Duration;

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Sitio {
    YouTube,
    Vimeo,
    TikTok,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Enlace {
    pub sitio: Sitio,
    pub id: String,
    /// Código que Vimeo añade a los videos no listados.
    clave: String,
    inicio: u32,
}

/// Los videos por enlace se guardan en la biblioteca con su dirección como ruta.
pub fn es_enlace(ruta: &str) -> bool {
    ruta.starts_with("https://") || ruta.starts_with("http://")
}

/// "90", "90s", "1m30s" o "1h2m3s".
fn segundos(texto: &str) -> u32 {
    let (mut total, mut numero) = (0u32, 0u32);
    for c in texto.chars() {
        let factor = match c {
            '0'..='9' => {
                numero = numero
                    .saturating_mul(10)
                    .saturating_add(c as u32 - '0' as u32);
                continue;
            }
            'h' => 3600,
            'm' => 60,
            's' => 1,
            _ => return 0,
        };
        total = total.saturating_add(numero.saturating_mul(factor));
        numero = 0;
    }
    total.saturating_add(numero)
}

pub fn con_protocolo(texto: &str) -> String {
    let texto = texto.trim();
    if es_enlace(texto) {
        texto.to_string()
    } else {
        format!("https://{texto}")
    }
}

pub fn analizar(texto: &str) -> Option<Enlace> {
    let url = Url::parse(&con_protocolo(texto)).ok()?;
    let host = url.host_str()?.trim_start_matches("www.");
    let host = host.strip_prefix("m.").unwrap_or(host);
    let partes: Vec<&str> = url.path_segments()?.filter(|p| !p.is_empty()).collect();
    let parametro = |nombre: &str| {
        url.query_pairs()
            .find(|(clave, _)| clave == nombre)
            .map(|(_, valor)| valor.into_owned())
    };
    let mut clave = String::new();
    let (sitio, id) = match host {
        "youtu.be" => (Sitio::YouTube, partes.first()?.to_string()),
        "youtube.com" | "music.youtube.com" | "youtube-nocookie.com" => (
            Sitio::YouTube,
            match partes.as_slice() {
                ["shorts" | "live" | "embed" | "v", id, ..] => id.to_string(),
                _ => parametro("v")?,
            },
        ),
        "vimeo.com" | "player.vimeo.com" => {
            let posicion = partes
                .iter()
                .position(|p| p.bytes().all(|b| b.is_ascii_digit()))?;
            clave = parametro("h")
                .or_else(|| partes.get(posicion + 1).map(|p| p.to_string()))
                .unwrap_or_default();
            (Sitio::Vimeo, partes[posicion].to_string())
        }
        "tiktok.com" => {
            let posicion = partes.iter().position(|p| *p == "video" || *p == "v1")?;
            (Sitio::TikTok, partes.get(posicion + 1)?.to_string())
        }
        _ => return None,
    };
    let valido = |t: &str| {
        t.bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
    };
    let id_correcto = match sitio {
        Sitio::YouTube => id.len() == 11 && valido(&id),
        _ => !id.is_empty() && id.bytes().all(|b| b.is_ascii_digit()),
    };
    if !id_correcto {
        return None;
    }
    if !valido(&clave) {
        clave.clear();
    }
    let inicio = parametro("t")
        .or_else(|| parametro("start"))
        .map_or(0, |t| segundos(&t));
    Some(Enlace {
        sitio,
        id,
        clave,
        inicio,
    })
}

impl Enlace {
    /// Dirección normal del video, sin parámetros de seguimiento.
    pub fn direccion(&self) -> String {
        match self.sitio {
            Sitio::YouTube if self.inicio > 0 => {
                format!(
                    "https://www.youtube.com/watch?v={}&t={}",
                    self.id, self.inicio
                )
            }
            Sitio::YouTube => format!("https://www.youtube.com/watch?v={}", self.id),
            Sitio::Vimeo if !self.clave.is_empty() => {
                format!("https://vimeo.com/{}/{}", self.id, self.clave)
            }
            Sitio::Vimeo => format!("https://vimeo.com/{}", self.id),
            Sitio::TikTok => format!("https://www.tiktok.com/@_/video/{}", self.id),
        }
    }

    pub fn nombre_sitio(&self) -> &'static str {
        match self.sitio {
            Sitio::YouTube => "YouTube",
            Sitio::Vimeo => "Vimeo",
            Sitio::TikTok => "TikTok",
        }
    }

    fn pagina(&self, bucle: bool, mudo: bool) -> String {
        let (sitio, src) = match self.sitio {
            Sitio::YouTube => ("youtube", String::new()),
            Sitio::Vimeo => {
                let clave = if self.clave.is_empty() {
                    String::new()
                } else {
                    format!("&h={}", self.clave)
                };
                (
                    "vimeo",
                    format!(
                        "https://player.vimeo.com/video/{}?autoplay=1&controls=0&title=0&byline=0&portrait=0&dnt=1&muted={}{clave}",
                        self.id,
                        u8::from(mudo)
                    ),
                )
            }
            Sitio::TikTok => (
                "tiktok",
                format!(
                    "https://www.tiktok.com/player/v1/{}?autoplay=1&controls=0&rel=0&music_info=0&description=0&muted={}",
                    self.id,
                    u8::from(mudo)
                ),
            ),
        };
        let datos = serde_json::json!({
            "sitio": sitio, "id": self.id, "src": src, "inicio": self.inicio,
            "bucle": bucle, "mudo": mudo,
        });
        include_str!("../assets/video_web.html").replace("/*DATOS*/null", &datos.to_string())
    }
}

pub fn cliente() -> Result<reqwest::blocking::Client, String> {
    reqwest::blocking::Client::builder()
        .user_agent("Mozilla/5.0 (compatible; ReadyShow)")
        .connect_timeout(Duration::from_secs(10))
        .timeout(Duration::from_secs(40))
        .build()
        .map_err(|_| "No se pudo preparar la conexión a Internet.".to_string())
}

pub struct Informacion {
    pub enlace: Enlace,
    pub titulo: String,
    pub miniatura: Option<Vec<u8>>,
}

/// Reconoce el enlace (también los cortos de TikTok) y consulta su título y miniatura.
pub fn consultar(texto: &str) -> Result<Informacion, String> {
    const NO_RECONOCIDO: &str =
        "Ese enlace no se puede reproducir. Sirven los de YouTube, Vimeo y TikTok.";
    let cliente = cliente()?;
    let enlace = match analizar(texto) {
        Some(enlace) => enlace,
        None => {
            let url = Url::parse(&con_protocolo(texto)).map_err(|_| NO_RECONOCIDO.to_string())?;
            if !url.host_str().is_some_and(|h| h.ends_with("tiktok.com")) {
                return Err(NO_RECONOCIDO.to_string());
            }
            let respuesta = cliente
                .get(url)
                .send()
                .map_err(|_| "No se pudo abrir el enlace. Revisa tu conexión.".to_string())?;
            analizar(respuesta.url().as_str()).ok_or(NO_RECONOCIDO)?
        }
    };
    let servicio = match enlace.sitio {
        Sitio::YouTube => "https://www.youtube.com/oembed?format=json",
        Sitio::Vimeo => "https://vimeo.com/api/oembed.json",
        Sitio::TikTok => "https://www.tiktok.com/oembed",
    };
    let consulta = Url::parse_with_params(servicio, [("url", enlace.direccion())])
        .map_err(|_| NO_RECONOCIDO.to_string())?;
    let respuesta = cliente
        .get(consulta)
        .send()
        .map_err(|_| "No se pudo consultar el video. Revisa tu conexión.".to_string())?;
    // Los sitios responden con error a los videos privados, borrados o que no se comparten.
    if respuesta.status().is_client_error() {
        return Err("Ese video no existe, es privado o no permite compartirse.".to_string());
    }
    let datos: serde_json::Value = respuesta.json().unwrap_or_default();
    let titulo = datos["title"]
        .as_str()
        .map(str::trim)
        .filter(|t| !t.is_empty())
        .map_or_else(
            || format!("Video de {}", enlace.nombre_sitio()),
            |t| t.chars().take(120).collect(),
        );
    let miniatura = datos["thumbnail_url"]
        .as_str()
        .and_then(|url| cliente.get(url).send().ok())
        .filter(|r| r.status().is_success())
        .and_then(|r| r.bytes().ok())
        .map(|b| b.to_vec());
    Ok(Informacion {
        enlace,
        titulo,
        miniatura,
    })
}

#[derive(Clone, Default, Debug)]
pub struct Estado {
    pub posicion: f64,
    pub duracion: f64,
    pub sonando: bool,
    pub error: Option<String>,
}

impl Estado {
    /// Aplica un aviso de la página del reproductor.
    pub fn recibir(&mut self, mensaje: &str) {
        let Ok(datos) = serde_json::from_str::<serde_json::Value>(mensaje) else {
            return;
        };
        if let Some(error) = datos["error"].as_str() {
            self.error = Some(error.to_string());
            self.sonando = false;
        }
        if let Some(v) = datos["posicion"].as_f64() {
            self.posicion = v;
        }
        if let Some(v) = datos["duracion"].as_f64() {
            self.duracion = v;
        }
        if let Some(v) = datos["sonando"].as_bool() {
            self.sonando = v;
        }
    }
}

pub enum Orden {
    Reproducir,
    Pausar,
    Ir(f64),
    Silenciar(bool),
}

impl Orden {
    pub fn script(&self) -> String {
        match self {
            Orden::Reproducir => "rs.reproducir()".to_string(),
            Orden::Pausar => "rs.pausar()".to_string(),
            Orden::Ir(segundos) => format!("rs.ir({segundos})"),
            Orden::Silenciar(mudo) => format!("rs.silenciar({mudo})"),
        }
    }
}

/// Reproductor dentro de la propia ventana de proyección (WebView2).
#[cfg(windows)]
mod nativo {
    use super::{Estado, Orden};
    use slint::winit_030::WinitWindowAccessor;
    use std::cell::RefCell;
    use std::path::Path;
    use std::rc::Rc;

    pub struct Reproductor {
        vista: wry::WebView,
        estado: Rc<RefCell<Estado>>,
    }

    thread_local! {
        // Debe vivir más que la vista: guarda la carpeta de datos del reproductor.
        static CONTEXTO: RefCell<Option<wry::WebContext>> = const { RefCell::new(None) };
    }

    fn area(tamano: slint::PhysicalSize) -> wry::Rect {
        wry::Rect {
            position: wry::dpi::PhysicalPosition::new(0, 0).into(),
            size: wry::dpi::PhysicalSize::new(tamano.width, tamano.height).into(),
        }
    }

    impl Reproductor {
        pub fn abrir(
            ventana: &slint::Window,
            carpeta: &Path,
            pagina: String,
        ) -> Result<Self, String> {
            let pagina = pagina.into_bytes();
            let estado = Rc::new(RefCell::new(Estado {
                sonando: true,
                ..Default::default()
            }));
            let recibido = Rc::clone(&estado);
            let tamano = ventana.size();
            let vista = CONTEXTO.with_borrow_mut(|contexto| {
                let contexto = contexto.get_or_insert_with(|| {
                    wry::WebContext::new(Some(carpeta.join("reproductor_web")))
                });
                ventana
                    .with_winit_window(|nativa| {
                        wry::WebViewBuilder::new_with_web_context(contexto)
                            .with_bounds(area(tamano))
                            .with_background_color((0, 0, 0, 255))
                            .with_autoplay(true)
                            .with_focused(false)
                            .with_devtools(false)
                            .with_custom_protocol("readyshow".into(), move |_, _| {
                                wry::http::Response::builder()
                                    .header("Content-Type", "text/html; charset=utf-8")
                                    .body(pagina.clone().into())
                                    .unwrap()
                            })
                            // Un clic en la marca del sitio no debe sacar la proyección del video.
                            .with_navigation_handler(|url| {
                                url.starts_with("readyshow://")
                                    || url.starts_with("http://readyshow.")
                            })
                            .with_new_window_req_handler(|_, _| wry::NewWindowResponse::Deny)
                            .with_ipc_handler(move |mensaje| {
                                recibido.borrow_mut().recibir(mensaje.body());
                            })
                            .with_url("readyshow://localhost/")
                            .build_as_child(nativa)
                    })
                    .ok_or("La pantalla de proyección no está abierta.")?
                    .map_err(|error| error.to_string())
            })?;
            Ok(Self { vista, estado })
        }

        pub fn estado(&self) -> Estado {
            self.estado.borrow().clone()
        }

        pub fn ordenar(&self, orden: &Orden) {
            match orden {
                Orden::Reproducir => self.estado.borrow_mut().sonando = true,
                Orden::Pausar => self.estado.borrow_mut().sonando = false,
                _ => {}
            }
            let _ = self.vista.evaluate_script(&orden.script());
        }

        pub fn ajustar(&self, ventana: &slint::Window) {
            let _ = self.vista.set_bounds(area(ventana.size()));
        }
    }
}

enum Motor {
    #[cfg(windows)]
    Nativo(nativo::Reproductor),
    Navegador(video_navegador::Reproductor),
}

thread_local! {
    static ACTIVO: RefCell<Option<Motor>> = const { RefCell::new(None) };
}

/// Reproduce el enlace sobre la ventana de proyección, que debe estar visible.
pub fn reproducir(
    ventana: &slint::Window,
    carpeta: &Path,
    enlace: &Enlace,
    bucle: bool,
    mudo: bool,
) -> Result<(), String> {
    detener();
    #[cfg(windows)]
    match nativo::Reproductor::abrir(ventana, carpeta, enlace.pagina(bucle, mudo)) {
        Ok(reproductor) => {
            ACTIVO.set(Some(Motor::Nativo(reproductor)));
            return Ok(());
        }
        Err(error) => eprintln!("Sin WebView2, se usa el navegador: {error}"),
    }
    reproducir_en_navegador(ventana, carpeta, enlace, bucle, mudo)
}

/// Identificador de la ventana en X11, para incrustar el reproductor de Linux.
fn ventana_x11(ventana: &slint::Window) -> Option<u64> {
    use slint::winit_030::WinitWindowAccessor;
    use slint::winit_030::winit::raw_window_handle::{HasWindowHandle, RawWindowHandle};
    #[allow(clippy::unnecessary_cast)] // c_ulong mide distinto en Windows y Linux
    ventana.with_winit_window(|nativa| match nativa.window_handle().ok()?.as_raw() {
        RawWindowHandle::Xlib(x) => Some(x.window as u64),
        RawWindowHandle::Xcb(x) => Some(u64::from(x.window.get())),
        _ => None,
    })?
}

/// En otro proceso: incrustado con WebKitGTK en Linux, o en un navegador.
pub fn reproducir_en_navegador(
    ventana: &slint::Window,
    carpeta: &Path,
    enlace: &Enlace,
    bucle: bool,
    mudo: bool,
) -> Result<(), String> {
    detener();
    let (posicion, tamano) = (ventana.position(), ventana.size());
    let reproductor = video_navegador::Reproductor::abrir(
        carpeta,
        enlace.pagina(bucle, mudo),
        (posicion.x, posicion.y, tamano.width, tamano.height),
        ventana_x11(ventana),
    )?;
    ACTIVO.set(Some(Motor::Navegador(reproductor)));
    Ok(())
}

pub fn detener() {
    // Se suelta fuera del préstamo: cerrar la vista puede procesar eventos.
    drop(ACTIVO.take());
}

pub fn activo() -> bool {
    ACTIVO.with_borrow(Option::is_some)
}

/// Un navegador es otra ventana: el proyector no puede quedar siempre encima de ella.
pub fn en_otra_ventana() -> bool {
    ACTIVO.with_borrow(|a| matches!(a, Some(Motor::Navegador(r)) if !r.incrustado))
}

pub fn estado() -> Option<Estado> {
    ACTIVO.with_borrow_mut(|a| {
        a.as_mut().map(|motor| match motor {
            #[cfg(windows)]
            Motor::Nativo(r) => r.estado(),
            Motor::Navegador(r) => r.estado(),
        })
    })
}

#[cfg_attr(not(windows), allow(unused_variables))]
pub fn ajustar(ventana: &slint::Window) {
    #[cfg(windows)]
    ACTIVO.with_borrow(|a| {
        if let Some(Motor::Nativo(r)) = a {
            r.ajustar(ventana);
        }
    });
}

fn ordenar(orden: Orden) {
    ACTIVO.with_borrow_mut(|a| match a {
        #[cfg(windows)]
        Some(Motor::Nativo(r)) => r.ordenar(&orden),
        Some(Motor::Navegador(r)) => r.ordenar(&orden),
        None => {}
    });
}

/// Devuelve si queda reproduciéndose.
pub fn alternar() -> bool {
    let sonando = !estado().is_some_and(|e| e.sonando);
    ordenar(if sonando {
        Orden::Reproducir
    } else {
        Orden::Pausar
    });
    sonando
}

pub fn silenciar(mudo: bool) {
    ordenar(Orden::Silenciar(mudo));
}

pub fn ir(porcentaje: f32) {
    if let Some(e) = estado().filter(|e| e.duracion > 0.0) {
        ordenar(Orden::Ir(
            e.duracion * f64::from(porcentaje.clamp(0.0, 1.0)),
        ));
    }
}

/// Explicación para el usuario de los errores que comunica la página.
pub fn explicar_error(codigo: &str) -> &'static str {
    match codigo {
        "no_existe" => "Ese video ya no existe o es privado.",
        "no_permitido" => "El dueño de ese video no permite verlo fuera de su sitio.",
        "navegador" => "Se cerró la ventana del video.",
        "conexion" => "No hay conexión con el sitio del video.",
        _ => "El sitio no pudo reproducir ese video.",
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_links_are_recognized() {
        for (texto, sitio, id, inicio) in [
            (
                "https://www.youtube.com/watch?v=aqz-KE-bpKQ&list=PL1&t=1m30s",
                Sitio::YouTube,
                "aqz-KE-bpKQ",
                90,
            ),
            (
                "youtu.be/aqz-KE-bpKQ?si=abc&t=45",
                Sitio::YouTube,
                "aqz-KE-bpKQ",
                45,
            ),
            (
                "https://m.youtube.com/shorts/aqz-KE-bpKQ",
                Sitio::YouTube,
                "aqz-KE-bpKQ",
                0,
            ),
            (
                "https://www.youtube.com/live/aqz-KE-bpKQ?feature=share",
                Sitio::YouTube,
                "aqz-KE-bpKQ",
                0,
            ),
            ("https://vimeo.com/76979871", Sitio::Vimeo, "76979871", 0),
            (
                "https://vimeo.com/channels/staffpicks/76979871",
                Sitio::Vimeo,
                "76979871",
                0,
            ),
            (
                "https://www.tiktok.com/@usuario/video/7106594312292453675?is_from_webapp=1",
                Sitio::TikTok,
                "7106594312292453675",
                0,
            ),
        ] {
            let enlace = analizar(texto).unwrap_or_else(|| panic!("{texto}"));
            assert_eq!(
                (enlace.sitio, enlace.id.as_str(), enlace.inicio),
                (sitio, id, inicio),
                "{texto}"
            );
            // Lo que se guarda en la biblioteca vuelve a dar el mismo video.
            assert_eq!(analizar(&enlace.direccion()).unwrap(), enlace, "{texto}");
        }
        assert_eq!(
            analizar("https://vimeo.com/123456/ab12cd").unwrap().clave,
            "ab12cd"
        );
    }

    #[test]
    fn other_links_are_rejected() {
        for texto in [
            "",
            "hola",
            "https://www.youtube.com/",
            "https://www.youtube.com/watch?v=\"><script>",
            "https://youtube.com.malo.com/watch?v=aqz-KE-bpKQ",
            "https://www.tiktok.com/@usuario",
            "https://ejemplo.com/video.mp4",
        ] {
            assert_eq!(analizar(texto), None, "{texto}");
        }
    }

    #[test]
    fn page_receives_the_video_and_options() {
        let pagina = analizar("https://youtu.be/aqz-KE-bpKQ")
            .unwrap()
            .pagina(true, false);
        assert!(!pagina.contains("/*DATOS*/"));
        assert!(pagina.contains(r#""id":"aqz-KE-bpKQ""#) && pagina.contains(r#""bucle":true"#));
    }
}
