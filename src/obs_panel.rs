//! Estado de la salida profesional para OBS: banner, rótulos, cuenta atrás y cortinilla.
//! Se maneja desde el panel web (`/panel`) y se guarda en `obs.json`.
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::io::Read;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, MutexGuard};

pub const MAX_IMAGEN: usize = 10 * 1024 * 1024;
pub const MAX_FONDO: u64 = 1024 * 1024 * 1024;
const MAX_ROTULOS: usize = 5;
const MAX_NOMBRES: usize = 300;

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(default)]
pub struct Banner {
    posicion: String, // "abajo" | "arriba" | "izquierda" | "derecha"
    alto: f32,        // % de la pantalla (abajo y arriba)
    ancho: f32,       // % de la pantalla (laterales)
    margen: f32,      // % de separación con el borde
    color_fondo: String,
    opacidad: f32,
    difuminado: bool,
    color_texto: String,
    color_referencia: String,
    tamano: f32, // tamaño máximo en píxeles sobre 1080; el texto se encoge hasta caber
    fuente: String,
    negrita: bool,
    mayusculas: bool,
    animacion: String, // "subir" | "fundido" | "barrido"
    transicion_ms: u32,
    medio: String,     // identificador de un fondo de la biblioteca; vacío = solo color
    oscurecer: f32,    // velo del color de fondo sobre la imagen o el video
    desenfoque: f32,   // px sobre 1080
    cursiva: bool,
    sombra: bool,
    interlineado: f32,
    desplazar: f32,    // sube o baja el texto, px sobre 1080
    efecto: String,    // "ninguno" | "particulas" | "luces"
    efecto_color: String,
    efecto_opacidad: f32,
    efecto_velocidad: f32,
    efecto_cantidad: f32,
}

impl Default for Banner {
    fn default() -> Self {
        Self {
            posicion: "abajo".into(),
            alto: 24.0,
            ancho: 34.0,
            margen: 0.0,
            color_fondo: "#0b1a2b".into(),
            opacidad: 0.85,
            difuminado: false,
            color_texto: "#ffffff".into(),
            color_referencia: "#ffd166".into(),
            tamano: 54.0,
            fuente: "Segoe UI".into(),
            negrita: true,
            mayusculas: false,
            animacion: "subir".into(),
            transicion_ms: 400,
            medio: String::new(),
            oscurecer: 0.45,
            desenfoque: 0.0,
            cursiva: false,
            sombra: true,
            interlineado: 1.22,
            desplazar: 0.0,
            efecto: "ninguno".into(),
            efecto_color: "#fff3b0".into(),
            efecto_opacidad: 0.45,
            efecto_velocidad: 0.5,
            efecto_cantidad: 0.5,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(default)]
pub struct Rotulo {
    nombre: String,
    texto_defecto: String,
    lista: Vec<String>, // "Pastor | Andrés Gómez" muestra "Pastor Andrés Gómez"
    al_aire: String,
    segundos: u32, // 0 = se queda; si no, vuelve al texto por defecto
    x: f32,
    y: f32,
    tamano: f32,
    color: String,
    color_fondo: String,
    opacidad: f32,
    fuente: String,
    negrita: bool,
    #[serde(skip)]
    hasta: u64,
}

impl Default for Rotulo {
    fn default() -> Self {
        Self {
            nombre: "Rótulo".into(),
            texto_defecto: String::new(),
            lista: Vec::new(),
            al_aire: String::new(),
            segundos: 0,
            x: 5.0,
            y: 78.0,
            tamano: 48.0,
            color: "#ffffff".into(),
            color_fondo: "#0b1a2b".into(),
            opacidad: 0.85,
            fuente: "Segoe UI".into(),
            negrita: true,
            hasta: 0,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(default)]
pub struct Cuenta {
    etiqueta: String,
    minutos: f32,
    color: String,
    tamano: f32,
    x: f32,
    y: f32,
    #[serde(skip)]
    fin: u64,
}

impl Default for Cuenta {
    fn default() -> Self {
        Self {
            etiqueta: "EMPEZAMOS EN".into(),
            minutos: 10.0,
            color: "#ffffff".into(),
            tamano: 150.0,
            x: 50.0,
            y: 50.0,
            fin: 0,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(default)]
pub struct Cortinilla {
    estilo: String, // "barrido" | "cortina" | "circulo" | "persianas" | "fundido"
    color1: String,
    color2: String,
    color_texto: String,
    texto: String,
    entrada_ms: u32,
    salida_ms: u32,
    /// Tapar la transmisión al cambiar de escena desde el panel.
    con_escenas: bool,
    #[serde(skip)]
    activa: bool,
    /// Límite para que un cambio de escena interrumpido no deje OBS tapado.
    #[serde(skip)]
    hasta: u64,
}

impl Default for Cortinilla {
    fn default() -> Self {
        Self {
            estilo: "barrido".into(),
            color1: "#0b1a2b".into(),
            color2: "#1b79cc".into(),
            color_texto: "#ffffff".into(),
            texto: String::new(),
            entrada_ms: 600,
            salida_ms: 600,
            con_escenas: false,
            activa: false,
            hasta: 0,
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(default)]
pub struct Ajustes {
    pub puerto: u16,
    pub iniciar_con_app: bool,
    pub solo_texto: bool,
    clave: String,
    /// El programa elige: banner con versículos y cantos, rótulos con lo demás.
    automatico: bool,
    ver_banner: bool,
    ver_rotulos: bool,
    banner: Banner,
    /// Los cantos usan `banner_cantos` en vez del diseño de la Biblia.
    cantos_aparte: bool,
    banner_cantos: Banner,
    rotulos: Vec<Rotulo>,
    cuenta: Cuenta,
    cortinilla: Cortinilla,
}

impl Default for Ajustes {
    fn default() -> Self {
        let rotulo = |nombre: &str, y| Rotulo {
            nombre: nombre.into(),
            y,
            ..Default::default()
        };
        Self {
            puerto: 8090,
            iniciar_con_app: false,
            solo_texto: false,
            clave: String::new(),
            automatico: true,
            ver_banner: true,
            ver_rotulos: true,
            banner: Banner::default(),
            cantos_aparte: false,
            banner_cantos: Banner::default(),
            rotulos: vec![rotulo("Nombres", 76.0), rotulo("Evento", 86.0)],
            cuenta: Cuenta::default(),
            cortinilla: Cortinilla::default(),
        }
    }
}

fn limitar(valor: &mut f32, min: f32, max: f32) {
    *valor = if valor.is_finite() {
        valor.clamp(min, max)
    } else {
        min
    };
}

fn recortar(texto: &mut String, max: usize) {
    if let Some((fin, _)) = texto.char_indices().nth(max) {
        texto.truncate(fin);
    }
}

/// Los colores llegan a CSS: solo se acepta `#rrggbb`.
fn color(valor: &mut String, defecto: &str) {
    let valido = valor.len() == 7
        && valor.starts_with('#')
        && valor[1..].bytes().all(|b| b.is_ascii_hexdigit());
    if !valido {
        *valor = defecto.into();
    }
}

fn opcion(valor: &mut String, opciones: &[&str]) {
    if !opciones.contains(&valor.as_str()) {
        *valor = opciones[0].into();
    }
}

const FUENTES: [&str; 8] = [
    "Segoe UI",
    "Arial",
    "Roboto",
    "Verdana",
    "Georgia",
    "Times New Roman",
    "Trebuchet MS",
    "Impact",
];

impl Banner {
    fn normalizar(&mut self) {
        let b = self;
        opcion(
            &mut b.posicion,
            &["abajo", "arriba", "izquierda", "derecha"],
        );
        opcion(&mut b.animacion, &["subir", "fundido", "barrido"]);
        opcion(&mut b.fuente, &FUENTES);
        limitar(&mut b.alto, 8.0, 60.0);
        limitar(&mut b.ancho, 15.0, 70.0);
        limitar(&mut b.margen, 0.0, 30.0);
        limitar(&mut b.opacidad, 0.0, 1.0);
        limitar(&mut b.tamano, 16.0, 200.0);
        b.transicion_ms = b.transicion_ms.min(3000);
        color(&mut b.color_fondo, "#0b1a2b");
        color(&mut b.color_texto, "#ffffff");
        color(&mut b.color_referencia, "#ffd166");
        limitar(&mut b.oscurecer, 0.0, 1.0);
        limitar(&mut b.desenfoque, 0.0, 40.0);
        limitar(&mut b.interlineado, 0.9, 2.0);
        limitar(&mut b.desplazar, -200.0, 200.0);
        opcion(&mut b.efecto, &["ninguno", "particulas", "luces"]);
        limitar(&mut b.efecto_opacidad, 0.0, 1.0);
        limitar(&mut b.efecto_velocidad, 0.0, 1.0);
        limitar(&mut b.efecto_cantidad, 0.0, 1.0);
        color(&mut b.efecto_color, "#fff3b0");
        if b.medio.len() != 16 || !b.medio.bytes().all(|c| c.is_ascii_hexdigit()) {
            b.medio.clear();
        }
    }
}

impl Ajustes {
    fn normalizar(&mut self) {
        if self.puerto == 0 {
            self.puerto = 8090;
        }
        self.banner.normalizar();
        self.banner_cantos.normalizar();
        self.rotulos.truncate(MAX_ROTULOS);
        for r in &mut self.rotulos {
            recortar(&mut r.nombre, 40);
            recortar(&mut r.texto_defecto, 200);
            recortar(&mut r.al_aire, 200);
            r.lista.truncate(MAX_NOMBRES);
            r.lista.iter_mut().for_each(|n| recortar(n, 200));
            r.lista.retain(|n| !n.trim().is_empty());
            r.segundos = r.segundos.min(3600);
            limitar(&mut r.x, 0.0, 95.0);
            limitar(&mut r.y, 0.0, 95.0);
            limitar(&mut r.tamano, 10.0, 400.0);
            limitar(&mut r.opacidad, 0.0, 1.0);
            opcion(&mut r.fuente, &FUENTES);
            color(&mut r.color, "#ffffff");
            color(&mut r.color_fondo, "#0b1a2b");
        }
        let c = &mut self.cuenta;
        recortar(&mut c.etiqueta, 100);
        limitar(&mut c.minutos, 0.1, 600.0);
        limitar(&mut c.tamano, 20.0, 500.0);
        limitar(&mut c.x, 0.0, 100.0);
        limitar(&mut c.y, 0.0, 100.0);
        color(&mut c.color, "#ffffff");
        let s = &mut self.cortinilla;
        opcion(
            &mut s.estilo,
            &["barrido", "cortina", "circulo", "persianas", "fundido"],
        );
        recortar(&mut s.texto, 100);
        s.entrada_ms = s.entrada_ms.clamp(100, 5000);
        s.salida_ms = s.salida_ms.clamp(100, 5000);
        color(&mut s.color1, "#0b1a2b");
        color(&mut s.color2, "#1b79cc");
        color(&mut s.color_texto, "#ffffff");
    }

    /// Lo que se puede exportar: nunca la clave ni las opciones propias de este equipo.
    fn publicos(&self) -> Value {
        let mut valor = serde_json::to_value(self).unwrap_or_default();
        if let Some(campos) = valor.as_object_mut() {
            for privado in ["clave", "puerto", "iniciar_con_app", "solo_texto"] {
                campos.remove(privado);
            }
        }
        valor
    }
}

#[derive(Deserialize)]
#[serde(tag = "accion", rename_all = "snake_case")]
enum Accion {
    Capa { capa: String, valor: bool },
    Automatico { valor: bool },
    Banner {
        ajustes: Banner,
        #[serde(default)]
        cantos: bool,
    },
    CantosAparte { valor: bool },
    QuitarFondo { id: String },
    RotuloAlAire { indice: usize, texto: String },
    RotuloGuardar { indice: usize, ajustes: Rotulo },
    RotuloNuevo { nombre: String },
    RotuloBorrar { indice: usize },
    Cuenta { ajustes: Cuenta },
    CuentaIniciar,
    CuentaParar,
    Cortinilla { ajustes: Cortinilla },
    CortinillaAlAire { valor: bool, max_ms: Option<u64> },
    QuitarImagen { tipo: String },
    Restaurar { ajustes: Box<Ajustes> },
}

#[derive(Clone)]
pub struct Imagen {
    pub bytes: Arc<[u8]>,
    pub mime: &'static str,
    version: u64,
}

struct Interno {
    ajustes: Ajustes,
    franja: Option<Imagen>,
    logo: Option<Imagen>,
}

impl Interno {
    fn imagen(&mut self, tipo: &str) -> Option<&mut Option<Imagen>> {
        match tipo {
            "franja" => Some(&mut self.franja),
            "logo" => Some(&mut self.logo),
            _ => None,
        }
    }
}

/// Fondo para el banner: de la biblioteca de la app o subido desde el editor.
#[derive(Clone, Serialize)]
pub struct Fondo {
    pub id: String,
    nombre: String,
    pub video: bool,
    /// Subido desde el editor: es una copia nuestra y se puede borrar.
    propio: bool,
    #[serde(skip)]
    pub ruta: PathBuf,
}

const IMAGENES: [&str; 5] = ["png", "jpg", "jpeg", "webp", "gif"];
const VIDEOS: [&str; 4] = ["mp4", "webm", "mov", "mkv"];

impl Fondo {
    fn nuevo(ruta: PathBuf, propio: bool) -> Option<Self> {
        let extension = ruta.extension()?.to_str()?.to_lowercase();
        let video = VIDEOS.contains(&extension.as_str());
        if !video && !IMAGENES.contains(&extension.as_str()) {
            return None;
        }
        // FNV-1a: el identificador se guarda en disco y debe ser el mismo siempre.
        let huella = ruta
            .to_string_lossy()
            .bytes()
            .fold(0xcbf29ce484222325u64, |h, b| {
                (h ^ b as u64).wrapping_mul(0x100000001b3)
            });
        Some(Self {
            id: format!("{huella:016x}"),
            nombre: ruta.file_name()?.to_string_lossy().into_owned(),
            video,
            propio,
            ruta,
        })
    }
}

type Biblioteca = Box<dyn Fn() -> Vec<String> + Send + Sync>;

pub struct PanelObs {
    carpeta: PathBuf,
    biblioteca: std::sync::OnceLock<Biblioteca>,
    interno: Mutex<Interno>,
}

#[derive(Clone, Copy, PartialEq)]
pub enum Texto {
    Nada,
    Biblia,
    Canto,
}

fn ahora_ms() -> u64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap_or_default()
        .as_millis() as u64
}

/// Reconoce la imagen por su contenido; SVG queda fuera porque puede llevar código.
fn tipo_imagen(bytes: &[u8]) -> Option<&'static str> {
    if bytes.starts_with(b"\x89PNG\r\n\x1a\n") {
        Some("image/png")
    } else if bytes.starts_with(b"\xff\xd8\xff") {
        Some("image/jpeg")
    } else if bytes.starts_with(b"RIFF") && bytes.get(8..12) == Some(b"WEBP") {
        Some("image/webp")
    } else {
        None
    }
}

/// Escribe en un temporal y lo renombra: un corte de luz no deja el archivo a medias.
fn escribir(ruta: &Path, datos: &[u8]) -> Result<(), String> {
    let temporal = ruta.with_extension("tmp");
    std::fs::write(&temporal, datos)
        .and_then(|_| std::fs::rename(&temporal, ruta))
        .map_err(|e| format!("No se pudo guardar {}: {e}", ruta.display()))
}

impl PanelObs {
    pub fn cargar(carpeta: &Path) -> Self {
        let ruta = carpeta.join("obs.json");
        let mut ajustes = match std::fs::read(&ruta) {
            Ok(datos) => serde_json::from_slice(&datos).unwrap_or_else(|error| {
                eprintln!("Ajustes de OBS dañados, se usan los de fábrica: {error}");
                let _ = std::fs::copy(&ruta, carpeta.join("obs.dañado.json"));
                Ajustes::default()
            }),
            Err(_) => Ajustes::default(),
        };
        ajustes.normalizar();
        for r in &mut ajustes.rotulos {
            // Un nombre con reloj no debe reaparecer al abrir la app otro día.
            if r.segundos > 0 {
                r.al_aire = r.texto_defecto.clone();
            }
        }
        let clave_nueva = ajustes.clave.len() != 32;
        if clave_nueva {
            let mut azar = [0u8; 16];
            // Sin azar no hay clave, y sin clave `autorizado` rechaza el panel.
            ajustes.clave = match getrandom::fill(&mut azar) {
                Ok(()) => azar.iter().map(|b| format!("{b:02x}")).collect(),
                Err(_) => String::new(),
            };
        }
        let leer = |tipo: &str| {
            let bytes = std::fs::read(carpeta.join(format!("obs_{tipo}.img"))).ok()?;
            Some(Imagen {
                mime: tipo_imagen(&bytes)?,
                bytes: bytes.into(),
                version: ahora_ms(),
            })
        };
        let panel = Self {
            carpeta: carpeta.to_path_buf(),
            biblioteca: Default::default(),
            interno: Mutex::new(Interno {
                franja: leer("franja"),
                logo: leer("logo"),
                ajustes,
            }),
        };
        // Se guarda ya: el enlace copiado del panel debe servir tras reiniciar.
        if clave_nueva && let Err(error) = panel.guardar(&panel.ajustes()) {
            eprintln!("{error}");
        }
        panel
    }

    fn bloquear(&self) -> MutexGuard<'_, Interno> {
        self.interno.lock().unwrap_or_else(|e| e.into_inner())
    }

    fn guardar(&self, ajustes: &Ajustes) -> Result<(), String> {
        let datos = serde_json::to_vec_pretty(ajustes).map_err(|e| e.to_string())?;
        escribir(&self.carpeta.join("obs.json"), &datos)
    }

    pub fn ajustes(&self) -> Ajustes {
        self.bloquear().ajustes.clone()
    }

    pub fn clave(&self) -> String {
        self.bloquear().ajustes.clave.clone()
    }

    pub fn autorizado(&self, clave: &str) -> bool {
        let interno = self.bloquear();
        !interno.ajustes.clave.is_empty() && interno.ajustes.clave == clave
    }

    /// Opciones que se cambian desde la propia aplicación.
    pub fn cambiar(&self, cambio: impl FnOnce(&mut Ajustes)) {
        let mut interno = self.bloquear();
        cambio(&mut interno.ajustes);
        interno.ajustes.normalizar();
        if let Err(error) = self.guardar(&interno.ajustes) {
            eprintln!("{error}");
        }
    }

    pub fn imagen(&self, tipo: &str) -> Option<Imagen> {
        self.bloquear().imagen(tipo)?.clone()
    }

    pub fn poner_imagen(&self, tipo: &str, bytes: Vec<u8>) -> Result<(), String> {
        let mime = tipo_imagen(&bytes).ok_or("Usa una imagen PNG, JPG o WebP.")?;
        let mut interno = self.bloquear();
        let destino = interno.imagen(tipo).ok_or("Imagen desconocida.")?;
        escribir(&self.carpeta.join(format!("obs_{tipo}.img")), &bytes)?;
        *destino = Some(Imagen {
            bytes: bytes.into(),
            mime,
            version: ahora_ms(),
        });
        Ok(())
    }

    /// Imágenes y videos de fondo que ya tiene la aplicación.
    pub fn usar_biblioteca(&self, rutas: impl Fn() -> Vec<String> + Send + Sync + 'static) {
        let _ = self.biblioteca.set(Box::new(rutas));
    }

    fn carpeta_fondos(&self) -> PathBuf {
        self.carpeta.join("obs_fondos")
    }

    /// Solo estos archivos se pueden pedir por la red.
    pub fn fondos(&self) -> Vec<Fondo> {
        let mut propios: Vec<Fondo> = std::fs::read_dir(self.carpeta_fondos())
            .into_iter()
            .flatten()
            .flatten()
            .filter_map(|e| Fondo::nuevo(e.path(), true))
            .collect();
        propios.sort_by_key(|f| f.nombre.to_lowercase());
        let app = self.biblioteca.get().map(|rutas| rutas()).unwrap_or_default();
        for fondo in app.into_iter().filter_map(|r| Fondo::nuevo(r.into(), false)) {
            if !propios.iter().any(|f| f.id == fondo.id) && fondo.ruta.is_file() {
                propios.push(fondo);
            }
        }
        propios
    }

    pub fn fondo(&self, id: &str) -> Option<Fondo> {
        self.fondos().into_iter().find(|f| f.id == id)
    }

    /// Guarda un fondo nuevo sin cargarlo en memoria. Devuelve su identificador.
    pub fn agregar_fondo(&self, nombre: &str, datos: impl Read) -> Result<String, String> {
        let error = |e: std::io::Error| format!("No se pudo guardar el fondo: {e}");
        let nombre: String = Path::new(nombre)
            .file_name()
            .unwrap_or_default()
            .to_string_lossy()
            .chars()
            .map(|c| if c.is_alphanumeric() || " .-_()".contains(c) { c } else { '_' })
            .collect();
        let carpeta = self.carpeta_fondos();
        let (base, extension) = nombre.rsplit_once('.').unwrap_or((&nombre, ""));
        let base: String = base.trim_matches(['.', ' ']).chars().take(80).collect();
        let base = if base.is_empty() { "fondo" } else { &base };
        let ruta = (1..1000)
            .map(|n| match n {
                1 => carpeta.join(format!("{base}.{extension}")),
                _ => carpeta.join(format!("{base} ({n}).{extension}")),
            })
            .find(|r| !r.exists())
            .ok_or("Ya hay demasiados fondos con ese nombre.")?;
        let fondo = Fondo::nuevo(ruta.clone(), true)
            .ok_or("Usa una imagen (PNG, JPG, WebP, GIF) o un video (MP4, WebM, MOV, MKV).")?;
        std::fs::create_dir_all(&carpeta).map_err(error)?;
        let temporal = carpeta.join(format!("{}-{}.parte", fondo.id, ahora_ms()));
        let guardado = std::fs::File::create(&temporal)
            .and_then(|mut f| std::io::copy(&mut datos.take(MAX_FONDO + 1), &mut f))
            .map_err(error)
            .and_then(|total| match total {
                0 => Err("El archivo está vacío.".into()),
                t if t > MAX_FONDO => Err("El fondo supera 1 GB.".into()),
                _ => std::fs::rename(&temporal, &ruta).map_err(error),
            });
        if guardado.is_err() {
            let _ = std::fs::remove_file(&temporal);
        }
        guardado.map(|_| fondo.id)
    }

    fn quitar_fondo(&self, id: &str) -> Result<(), String> {
        let fondo = self.fondo(id).ok_or("Ese fondo ya no existe.")?;
        if !fondo.propio {
            return Err("Ese fondo es de la biblioteca: quítalo desde la aplicación.".into());
        }
        std::fs::remove_file(&fondo.ruta).map_err(|e| format!("No se pudo borrar: {e}"))
    }

    pub fn accion(&self, cuerpo: &[u8]) -> Result<(), String> {
        let accion = serde_json::from_slice(cuerpo).map_err(|e| format!("Orden no válida: {e}"))?;
        self.aplicar(accion, ahora_ms())
    }

    fn aplicar(&self, accion: Accion, ahora: u64) -> Result<(), String> {
        const NO_ROTULO: &str = "Ese rótulo ya no existe.";
        let mut interno = self.bloquear();
        let a = &mut interno.ajustes;
        match accion {
            Accion::Capa { capa, valor } => {
                match capa.as_str() {
                    "banner" => a.ver_banner = valor,
                    "rotulos" => a.ver_rotulos = valor,
                    _ => return Err("Capa desconocida.".into()),
                }
                a.automatico = false;
            }
            Accion::Automatico { valor } => a.automatico = valor,
            Accion::Banner { ajustes, cantos } => {
                if cantos {
                    a.banner_cantos = ajustes;
                } else {
                    a.banner = ajustes;
                }
            }
            Accion::CantosAparte { valor } => {
                if valor && !a.cantos_aparte && a.banner_cantos == Banner::default() {
                    a.banner_cantos = a.banner.clone(); // se empieza desde lo que ya se ve
                }
                a.cantos_aparte = valor;
            }
            Accion::QuitarFondo { id } => {
                drop(interno);
                return self.quitar_fondo(&id);
            }
            Accion::RotuloAlAire { indice, texto } => {
                let r = a.rotulos.get_mut(indice).ok_or(NO_ROTULO)?;
                r.hasta = if r.segundos > 0 && texto != r.texto_defecto {
                    ahora + r.segundos as u64 * 1000
                } else {
                    0
                };
                r.al_aire = texto;
            }
            Accion::RotuloGuardar { indice, ajustes } => {
                let r = a.rotulos.get_mut(indice).ok_or(NO_ROTULO)?;
                // Editar un rótulo no cambia lo que está al aire.
                let (al_aire, hasta) = (std::mem::take(&mut r.al_aire), r.hasta);
                *r = Rotulo {
                    al_aire,
                    hasta,
                    ..ajustes
                };
            }
            Accion::RotuloNuevo { nombre } => {
                if a.rotulos.len() >= MAX_ROTULOS {
                    return Err(format!("Puedes tener hasta {MAX_ROTULOS} rótulos."));
                }
                a.rotulos.push(Rotulo {
                    nombre,
                    ..Default::default()
                });
            }
            Accion::RotuloBorrar { indice } => {
                if indice >= a.rotulos.len() {
                    return Err(NO_ROTULO.into());
                }
                a.rotulos.remove(indice);
            }
            Accion::Cuenta { ajustes } => {
                a.cuenta = Cuenta {
                    fin: a.cuenta.fin,
                    ..ajustes
                }
            }
            Accion::CuentaIniciar => {
                a.cuenta.fin = ahora + (a.cuenta.minutos as f64 * 60_000.0) as u64;
            }
            Accion::CuentaParar => a.cuenta.fin = 0,
            Accion::Cortinilla { ajustes } => {
                a.cortinilla = Cortinilla {
                    activa: a.cortinilla.activa,
                    hasta: a.cortinilla.hasta,
                    ..ajustes
                }
            }
            Accion::CortinillaAlAire { valor, max_ms } => {
                a.cortinilla.activa = valor;
                a.cortinilla.hasta = max_ms.map_or(0, |ms| ahora + ms.min(60_000));
            }
            Accion::QuitarImagen { tipo } => {
                *interno.imagen(&tipo).ok_or("Imagen desconocida.")? = None;
                let _ = std::fs::remove_file(self.carpeta.join(format!("obs_{tipo}.img")));
                return Ok(());
            }
            Accion::Restaurar { ajustes } => {
                *a = Ajustes {
                    puerto: a.puerto,
                    iniciar_con_app: a.iniciar_con_app,
                    solo_texto: a.solo_texto,
                    clave: std::mem::take(&mut a.clave),
                    ..*ajustes
                };
            }
        }
        a.normalizar();
        self.guardar(a)
    }

    /// Lo que pintan las fuentes de OBS. `texto`: qué se proyecta en este momento.
    pub fn salida(&self, texto: Texto) -> Value {
        self.salida_en(texto, ahora_ms())
    }

    fn salida_en(&self, texto: Texto, ahora: u64) -> Value {
        let interno = self.bloquear();
        let a = &interno.ajustes;
        let restante = a.cuenta.fin.saturating_sub(ahora);
        let (banner, rotulos) = if restante > 0 {
            (false, false) // la cuenta atrás va sola
        } else if a.automatico {
            let hay_texto = texto != Texto::Nada;
            (hay_texto, !hay_texto)
        } else {
            (a.ver_banner, a.ver_rotulos)
        };
        let lista: Vec<Value> = a
            .rotulos
            .iter()
            .map(|r| {
                let vencido = r.hasta > 0 && ahora >= r.hasta;
                json!({
                    "texto": if vencido { &r.texto_defecto } else { &r.al_aire },
                    "restante_ms": if vencido { 0 } else { r.hasta.saturating_sub(ahora) },
                    "x": r.x, "y": r.y, "tamano": r.tamano, "color": r.color,
                    "color_fondo": r.color_fondo, "opacidad": r.opacidad,
                    "fuente": r.fuente, "negrita": r.negrita,
                })
            })
            .collect();
        let c = &a.cortinilla;
        json!({
            "ver_banner": banner,
            "ver_rotulos": rotulos,
            "banner": if a.cantos_aparte && texto == Texto::Canto { &a.banner_cantos } else { &a.banner },
            "rotulos": lista,
            "cuenta": {
                "restante_ms": restante, "etiqueta": a.cuenta.etiqueta, "color": a.cuenta.color,
                "tamano": a.cuenta.tamano, "x": a.cuenta.x, "y": a.cuenta.y,
            },
            "cortinilla": {
                "activa": c.activa && (c.hasta == 0 || ahora < c.hasta),
                "estilo": c.estilo, "color1": c.color1, "color2": c.color2, "texto": c.texto,
                "color_texto": c.color_texto, "entrada_ms": c.entrada_ms, "salida_ms": c.salida_ms,
            },
            "franja": interno.franja.as_ref().map_or(0, |i| i.version),
            "logo": interno.logo.as_ref().map_or(0, |i| i.version),
        })
    }

    pub fn estado(&self, texto: Texto) -> Value {
        let salida = self.salida(texto);
        let ajustes = self.bloquear().ajustes.publicos();
        json!({ "ajustes": ajustes, "salida": salida, "fuentes": FUENTES })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn orden(panel: &PanelObs, ahora: u64, valor: Value) -> Result<(), String> {
        panel.aplicar(serde_json::from_value(valor).unwrap(), ahora)
    }

    #[test]
    fn automatic_mode_switches_layers_and_manual_choice_wins() {
        let carpeta = tempfile::tempdir().unwrap();
        let panel = PanelObs::cargar(carpeta.path());
        let capas = |hay| {
            let texto = if hay { Texto::Biblia } else { Texto::Nada };
            let s = panel.salida_en(texto, 0);
            (s["ver_banner"] == true, s["ver_rotulos"] == true)
        };
        assert_eq!(capas(true), (true, false));
        assert_eq!(capas(false), (false, true));
        orden(
            &panel,
            0,
            json!({"accion":"capa","capa":"banner","valor":false}),
        )
        .unwrap();
        assert_eq!(capas(true), (false, true));
        orden(&panel, 0, json!({"accion":"automatico","valor":true})).unwrap();
        assert_eq!(capas(true), (true, false));
    }

    #[test]
    fn label_returns_to_default_and_survives_edits() {
        let carpeta = tempfile::tempdir().unwrap();
        let panel = PanelObs::cargar(carpeta.path());
        let guardar = json!({"accion":"rotulo_guardar","indice":0,"ajustes":
            {"nombre":"Nombres","texto_defecto":"Iglesia","segundos":30,"x":500.0,"color":"red;}"}});
        orden(&panel, 0, guardar.clone()).unwrap();
        orden(
            &panel,
            1000,
            json!({"accion":"rotulo_al_aire","indice":0,"texto":"Pastor Ana"}),
        )
        .unwrap();
        orden(&panel, 2000, guardar).unwrap();
        let rotulo = |ahora| panel.salida_en(Texto::Nada, ahora)["rotulos"][0].clone();
        assert_eq!(rotulo(30_999)["texto"], "Pastor Ana");
        assert_eq!(rotulo(31_000)["texto"], "Iglesia");
        assert_eq!(rotulo(0)["x"], 95.0);
        assert_eq!(rotulo(0)["color"], "#ffffff");
        assert!(orden(&panel, 0, json!({"accion":"rotulo_borrar","indice":9})).is_err());
    }

    #[test]
    fn countdown_hides_other_layers_and_curtain_expires() {
        let carpeta = tempfile::tempdir().unwrap();
        let panel = PanelObs::cargar(carpeta.path());
        orden(
            &panel,
            0,
            json!({"accion":"cuenta","ajustes":{"minutos":1.0}}),
        )
        .unwrap();
        orden(&panel, 0, json!({"accion":"cuenta_iniciar"})).unwrap();
        let s = panel.salida_en(Texto::Biblia, 59_000);
        assert_eq!(s["cuenta"]["restante_ms"], 1000);
        assert_eq!(
            (&s["ver_banner"], &s["ver_rotulos"]),
            (&json!(false), &json!(false))
        );
        assert_eq!(panel.salida_en(Texto::Biblia, 60_000)["ver_banner"], true);
        let cubrir = json!({"accion":"cortinilla_al_aire","valor":true,"max_ms":5000});
        orden(&panel, 0, cubrir).unwrap();
        assert_eq!(panel.salida_en(Texto::Biblia, 4999)["cortinilla"]["activa"], true);
        assert_eq!(panel.salida_en(Texto::Biblia, 5000)["cortinilla"]["activa"], false);
    }

    #[test]
    fn settings_persist_without_exposing_the_key_or_live_curtain() {
        let carpeta = tempfile::tempdir().unwrap();
        let panel = PanelObs::cargar(carpeta.path());
        assert_eq!(PanelObs::cargar(carpeta.path()).clave(), panel.clave());
        panel.cambiar(|a| a.puerto = 9001);
        orden(
            &panel,
            0,
            json!({"accion":"cortinilla_al_aire","valor":true,"max_ms":null}),
        )
        .unwrap();
        panel
            .poner_imagen("logo", b"\x89PNG\r\n\x1a\nresto".to_vec())
            .unwrap();
        assert!(
            panel
                .poner_imagen("logo", b"<svg onload=x>".to_vec())
                .is_err()
        );
        assert!(
            panel
                .poner_imagen("../x", b"\xff\xd8\xff".to_vec())
                .is_err()
        );
        let clave = panel.clave();
        assert!(panel.autorizado(&clave) && !panel.autorizado(""));
        assert!(!panel.estado(Texto::Nada).to_string().contains(&clave));

        let otra = PanelObs::cargar(carpeta.path());
        assert_eq!((otra.ajustes().puerto, otra.clave()), (9001, clave.clone()));
        assert_eq!(otra.salida(Texto::Nada)["cortinilla"]["activa"], false);
        assert_eq!(otra.imagen("logo").unwrap().mime, "image/png");
        let copia = json!({"accion":"restaurar","ajustes":{"puerto":1,"clave":"x","rotulos":[]}});
        orden(&otra, 0, copia).unwrap();
        assert_eq!((otra.ajustes().puerto, otra.clave()), (9001, clave));
        assert!(otra.ajustes().rotulos.is_empty());

        std::fs::write(carpeta.path().join("obs.json"), b"{roto").unwrap();
        assert_eq!(PanelObs::cargar(carpeta.path()).ajustes().puerto, 8090);
        assert!(carpeta.path().join("obs.dañado.json").exists());
    }

    #[test]
    fn songs_can_have_their_own_banner_design() {
        let carpeta = tempfile::tempdir().unwrap();
        let panel = PanelObs::cargar(carpeta.path());
        let alto = |texto| panel.salida_en(texto, 0)["banner"]["alto"].as_f64().unwrap();
        orden(&panel, 0, json!({"accion":"banner","ajustes":{"alto":30.0}})).unwrap();
        orden(&panel, 0, json!({"accion":"cantos_aparte","valor":true})).unwrap();
        assert_eq!((alto(Texto::Biblia), alto(Texto::Canto)), (30.0, 30.0));
        let cantos = json!({"accion":"banner","cantos":true,"ajustes":{"alto":15.0,"medio":"../x"}});
        orden(&panel, 0, cantos).unwrap();
        assert_eq!((alto(Texto::Biblia), alto(Texto::Canto)), (30.0, 15.0));
        assert_eq!(panel.salida_en(Texto::Canto, 0)["banner"]["medio"], "");
        orden(&panel, 0, json!({"accion":"cantos_aparte","valor":false})).unwrap();
        assert_eq!(alto(Texto::Canto), 30.0);
    }

    #[test]
    fn backgrounds_come_only_from_the_library_or_uploads() {
        let carpeta = tempfile::tempdir().unwrap();
        let de_la_app = carpeta.path().join("culto.mp4");
        std::fs::write(&de_la_app, b"video").unwrap();
        let panel = PanelObs::cargar(carpeta.path());
        let ruta = de_la_app.to_string_lossy().into_owned();
        panel.usar_biblioteca(move || vec![ruta.clone(), "falta.png".into(), "clave.txt".into()]);

        let id = panel.agregar_fondo("../../Cielo azul.PNG", &b"uno"[..]).unwrap();
        assert_ne!(panel.agregar_fondo("Cielo azul.PNG", &b"dos"[..]).unwrap(), id);
        assert!(panel.agregar_fondo("virus.exe", &b"x"[..]).is_err());
        assert!(panel.agregar_fondo("vacio.png", &b""[..]).is_err());
        let fondos = panel.fondos();
        let nombres: Vec<_> = fondos.iter().map(|f| (f.nombre.as_str(), f.video)).collect();
        let esperado = [("Cielo azul (2).PNG", false), ("Cielo azul.PNG", false), ("culto.mp4", true)];
        assert_eq!(nombres, esperado);
        assert!(!serde_json::to_string(&fondos).unwrap().contains("obs_fondos"));
        assert!(panel.fondo(&id).unwrap().ruta.starts_with(carpeta.path().join("obs_fondos")));

        let quitar = |id: &str| orden(&panel, 0, json!({"accion":"quitar_fondo","id":id}));
        assert!(quitar(&fondos[2].id).is_err() && de_la_app.exists());
        quitar(&id).unwrap();
        assert!(panel.fondo(&id).is_none());
    }
}
