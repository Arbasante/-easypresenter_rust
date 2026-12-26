#![windows_subsystem = "windows"]
mod bible_seed;
mod data_paths;
mod easyworship;
mod imagen_web;
mod libreoffice;
mod media_path;
mod memory_policy;
mod obs_panel;
mod obs_server;
mod online_backup;
mod pantallas;
mod remote_control;
use obs_server::EstadoOverlay;
mod preview_resolution;
mod previa;
mod projector_window;
mod qr;
mod text_clipboard;
mod video_navegador;
mod video_web;
mod windows_runtime;
use directories::ProjectDirs;
use lru::LruCache;
use rayon::prelude::*;
use regex::Regex;
use rusqlite::{Connection, Result};
use serde::{Deserialize, Serialize};
use slint::Model;
use slint::{ComponentHandle, ModelRc, SharedPixelBuffer, SharedString, VecModel};
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::LazyLock;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, RwLock};
use std::thread;

// ── Configuración persistente ────────────────────────────────────────────────
#[derive(Serialize, Deserialize, Clone, Copy, Debug, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
enum TemaInterfaz {
    Blanco,
    AzulOscuro,
    Negro,
}

impl TemaInterfaz {
    fn desde_flags(oscuro: bool, negro: bool) -> Self {
        if negro {
            Self::Negro
        } else if oscuro {
            Self::AzulOscuro
        } else {
            Self::Blanco
        }
    }
}

#[derive(Serialize, Deserialize, Default, Clone)]  
struct ConfigApp {
    // Galería de fondos
    biblias_image_paths: Vec<String>,
    cantos_image_paths: Vec<String>,
    biblias_video_paths: Vec<String>,
    cantos_video_paths: Vec<String>,
    #[serde(default)]
    tema_oscuro: bool,
    #[serde(default)]
    tema: Option<TemaInterfaz>,
    biblias_selected_img: i32,
    cantos_selected_img: i32,
    biblias_selected_vid: i32,
    cantos_selected_vid: i32,
    biblias_video_path: String,
    cantos_video_path: String,

    // Apariencia
    biblias_bg_type: String,
    cantos_bg_type: String,
    biblias_font_color: [u8; 3], // [r, g, b]
    cantos_font_color: [u8; 3],
    biblias_fondo_opacity: f32,
    cantos_fondo_opacity: f32,
    biblias_font_scale: f32,
    cantos_font_scale: f32,

    // Multimedia proyectable (imágenes y vídeos)
    multimedia_paths: Vec<String>,
    multimedia_names: Vec<String>,
    multimedia_aspectos: Vec<String>,
    video_paths: Vec<String>,
    video_names: Vec<String>,
    video_loops: Vec<bool>,

    // Márgenes del proyector
    margen_izquierdo: f32,
    margen_derecho: f32,
    margen_superior: f32,
    margen_inferior: f32,

    // Fondo predeterminado
    default_bg_type: String,
    default_bg_idx: i32,

    // Roles de pantallas para Stage Display: (id_pantalla, rol)
    #[serde(default)]
    pantallas_roles: Vec<(i32, i32)>,

    // Si hay 2da pantalla detectada, abre el proyector ahí automáticamente al iniciar
    #[serde(default = "default_true")]
    auto_proyectar_inicio: bool,

    #[serde(default = "default_font")]
    proyeccion_font_family: String,

    #[serde(default)]
    gemini_api_key: String,

    // Pantalla pequeña de previsualización
    #[serde(default)]
    previa_oculta: bool,
    #[serde(default)]
    previa_flotante: bool,
    /// Alto anclada, x, y y ancho flotante; `None` son los valores iniciales.
    #[serde(default)]
    previa_medidas: Option<[f32; 4]>,
}

fn default_true() -> bool {
    true
}
fn default_font() -> String {
    "Google Sans".to_string()
}

fn config_path(user_data_dir: &std::path::Path) -> std::path::PathBuf {
    user_data_dir.join("config.json")
}

fn cargar_config(user_data_dir: &std::path::Path) -> ConfigApp {
    let path = config_path(user_data_dir);
    if let Ok(data) = std::fs::read_to_string(&path) {
        serde_json::from_str(&data).unwrap_or_default()
    } else {
        let mut cfg = ConfigApp::default();
        cfg.biblias_bg_type = "negro".to_string();
        cfg.cantos_bg_type = "negro".to_string();
        cfg.biblias_font_color = [255, 255, 255];
        cfg.cantos_font_color = [255, 255, 255];
        cfg.biblias_font_scale = 1.0;
        cfg.cantos_font_scale = 1.0;
        cfg.proyeccion_font_family = "Google Sans".to_string();
        cfg
    }
}

fn verificar_integridad_db(conn: &Connection) -> bool {
    // 1. Vuelca cualquier dato pendiente en el WAL hacia el archivo principal.
    //    Si esto falla, es una señal fuerte de que el archivo está dañado.
    let checkpoint_ok = conn
        .execute_batch("PRAGMA wal_checkpoint(TRUNCATE);")
        .is_ok();

    // 2. Integrity check real de SQLite (recorre todas las páginas del archivo).
    let integridad: String = conn
        .query_row("PRAGMA integrity_check", [], |row| row.get(0))
        .unwrap_or_else(|_| "error".to_string());

    checkpoint_ok && integridad == "ok"
}

/// Detiene AMBOS reproductores de video (fondo y biblioteca) y limpia
/// la capa de video de biblioteca en el proyector. Debe llamarse SIEMPRE
/// que se vaya a proyectar algo que no sea el video de biblioteca en
/// curso (estrofa, imagen de multimedia, página de PDF, etc.), para
/// evitar que el audio de un video de biblioteca siga sonando "detrás"
/// de otro contenido.
fn detener_todo_video(
    p: &ProjectorWindow,
    vp_fondo: &Arc<Mutex<NativeVideoPlayer>>,
    vp_biblioteca: &Arc<Mutex<NativeVideoPlayer>>,
) {
    vp_fondo.lock().unwrap().detener();
    vp_biblioteca.lock().unwrap().detener();
    detener_video_web(p);
    p.set_mostrar_video_biblioteca(false);
    p.set_biblioteca_video_frame(slint::Image::default());
}

/// Cierra el video por enlace y devuelve el proyector a su lugar, encima de todo.
fn detener_video_web(p: &ProjectorWindow) {
    video_web::detener();
    p.set_encima(true);
}

thread_local! {
    static RECIBIR_IMAGEN: RefCell<Option<Rc<dyn Fn()>>> = const { RefCell::new(None) };
    static RECIBIR_VIDEO: RefCell<Option<Rc<dyn Fn()>>> = const { RefCell::new(None) };
}

/// Ejecuta en el hilo de la ventana lo que quedó listo en otro hilo.
fn ejecutar_pendiente(cual: &'static std::thread::LocalKey<RefCell<Option<Rc<dyn Fn()>>>>) {
    if let Some(accion) = cual.with_borrow(Clone::clone) {
        accion();
    }
}

/// Se proyecta otra cosa: la estrofa o versículo donde iba pasa de rojo a azul.
fn dejar_estrofa(ui: &AppWindow) {
    let ultima = ui.get_active_estrofa_index();
    if ultima >= 0 {
        ui.set_active_estrofa_index(-1);
        ui.set_preview_estrofa_index(ultima);
    }
}

/// Se proyecta otra cosa: la última página del PDF pasa de rojo a azul.
fn dejar_pdf(ui: &AppWindow) {
    ui.set_pdf_en_vivo(-1);
    ui.set_active_pdf_page(-1);
}

/// Atajos de la lista de favoritos a la última página proyectada de cada PDF.
fn actualizar_atajos_pdf(ui: &AppWindow, pdfs: &[PdfData]) {
    let atajos: Vec<AtajoPdf> = pdfs
        .iter()
        .enumerate()
        .filter_map(|(i, pdf)| {
            Some(AtajoPdf {
                pdf: i as i32,
                nombre: SharedString::from(&pdf.name),
                pagina: pdf.ultima? as i32,
            })
        })
        .collect();
    ui.set_atajos_pdf(ModelRc::from(Rc::new(VecModel::from(atajos))));
}

/// Verifica específicamente que la base de cantos tenga datos coherentes:
/// no solo que la tabla `cantos` exista, sino que además tenga registros
/// en `diapositivas` (que es justo lo que fallaba: lista cargaba pero al
/// abrir un canto no había letra).
fn verificar_datos_cantos(conn: &Connection) -> bool {
    let total_cantos: i64 = conn
        .query_row("SELECT COUNT(*) FROM cantos", [], |r| r.get(0))
        .unwrap_or(0);
    if total_cantos == 0 {
        return false;
    }

    let total_diapositivas: i64 = conn
        .query_row("SELECT COUNT(*) FROM diapositivas", [], |r| r.get(0))
        .unwrap_or(0);
    if total_diapositivas == 0 {
        return false;
    }

    // Chequeo de coherencia: al menos el primer canto debe tener estrofas.
    // Si esto da 0, es exactamente el síntoma reportado: la lista carga
    // pero al hacer clic no aparece nada.
    let primer_canto_id: Option<i32> = conn
        .query_row("SELECT id FROM cantos ORDER BY id LIMIT 1", [], |r| {
            r.get(0)
        })
        .ok();
    if let Some(id) = primer_canto_id {
        let estrofas_primero: i64 = conn
            .query_row(
                "SELECT COUNT(*) FROM diapositivas WHERE canto_id = ?",
                [id],
                |r| r.get(0),
            )
            .unwrap_or(0);
        if estrofas_primero == 0 {
            return false;
        }
    }

    true
}

fn guardar_config(user_data_dir: &std::path::Path, cfg: &ConfigApp) {
    if let Ok(data) = serde_json::to_string_pretty(cfg) {
        let _ = std::fs::write(config_path(user_data_dir), data);
    }
}

// ── Decodificador Base64 e Integración con Gemini Imagen ─────────────────────
fn decode_base64_data(s: &str) -> std::result::Result<Vec<u8>, String> {
    let mut clean: Vec<u8> = s.bytes().filter(|b| !b.is_ascii_whitespace()).collect();
    while clean.last() == Some(&b'=') {
        clean.pop();
    }
    if clean.is_empty() {
        return Err("Cadena base64 vacía".to_string());
    }
    let decode_char = |b: u8| -> std::result::Result<u8, String> {
        match b {
            b'A'..=b'Z' => Ok(b - b'A'),
            b'a'..=b'z' => Ok(b - b'a' + 26),
            b'0'..=b'9' => Ok(b - b'0' + 52),
            b'+' | b'-' => Ok(62),
            b'/' | b'_' => Ok(63),
            _ => Err(format!("Carácter base64 inválido: {}", b as char)),
        }
    };
    let mut out = Vec::with_capacity(clean.len() * 3 / 4);
    for chunk in clean.chunks(4) {
        let b0 = decode_char(chunk[0])?;
        let b1 = if chunk.len() > 1 {
            decode_char(chunk[1])?
        } else {
            0
        };
        let b2 = if chunk.len() > 2 {
            decode_char(chunk[2])?
        } else {
            0
        };
        let b3 = if chunk.len() > 3 {
            decode_char(chunk[3])?
        } else {
            0
        };

        out.push((b0 << 2) | (b1 >> 4));
        if chunk.len() > 2 {
            out.push(((b1 & 0x0F) << 4) | (b2 >> 2));
        }
        if chunk.len() > 3 {
            out.push(((b2 & 0x03) << 6) | b3);
        }
    }
    Ok(out)
}

fn llamar_gemini_imagen_api(api_key: &str, prompt: &str) -> std::result::Result<Vec<u8>, String> {
    let key = api_key.trim();
    if key.is_empty() {
        return Err(
            "API Key de Gemini no configurada. Ve a Configuración > Configuración IA.".to_string(),
        );
    }

    let client = reqwest::blocking::Client::builder()
        .timeout(std::time::Duration::from_secs(90))
        .build()
        .map_err(|e| format!("Error inicializando cliente HTTP: {}", e))?;

    let url = format!(
        "https://generativelanguage.googleapis.com/v1beta/models/imagen-3.0-generate-002:predict?key={}",
        key
    );

    let payload = serde_json::json!({
        "instances": [
            {
                "prompt": prompt
            }
        ],
        "parameters": {
            "sampleCount": 1,
            "aspectRatio": "16:9",
            "outputMimeType": "image/jpeg"
        }
    });

    let resp = client
        .post(&url)
        .header("Content-Type", "application/json")
        .body(payload.to_string())
        .send()
        .map_err(|e| format!("Error al conectar con Google Gemini: {}", e))?;

    let status = resp.status();
    let text = resp
        .text()
        .map_err(|e| format!("Error leyendo respuesta de Gemini: {}", e))?;

    if !status.is_success() {
        if let Ok(json_err) = serde_json::from_str::<serde_json::Value>(&text) {
            if let Some(msg) = json_err
                .get("error")
                .and_then(|e| e.get("message"))
                .and_then(|m| m.as_str())
            {
                return Err(format!("Gemini API: {}", msg));
            }
        }
        return Err(format!("Error de Gemini API (código {})", status.as_u16()));
    }

    let json_resp: serde_json::Value = serde_json::from_str(&text)
        .map_err(|e| format!("Error procesando respuesta JSON de Gemini: {}", e))?;

    if let Some(predictions) = json_resp.get("predictions").and_then(|p| p.as_array()) {
        if let Some(pred) = predictions.first() {
            if let Some(b64) = pred.get("bytesBase64Encoded").and_then(|b| b.as_str()) {
                return decode_base64_data(b64);
            }
            if let Some(b64) = pred.get("b64").and_then(|b| b.as_str()) {
                return decode_base64_data(b64);
            }
            if let Some(url_img) = pred.get("url").and_then(|u| u.as_str()) {
                let img_resp = client
                    .get(url_img)
                    .send()
                    .map_err(|e| format!("Error descargando imagen: {}", e))?;
                return img_resp
                    .bytes()
                    .map(|b| b.to_vec())
                    .map_err(|e| format!("Error procesando bytes de imagen: {}", e));
            }
        }
    }

    if let Some(candidates) = json_resp.get("candidates").and_then(|c| c.as_array()) {
        if let Some(cand) = candidates.first() {
            if let Some(parts) = cand
                .get("content")
                .and_then(|c| c.get("parts"))
                .and_then(|p| p.as_array())
            {
                for part in parts {
                    if let Some(inline) = part.get("inlineData") {
                        if let Some(data) = inline.get("data").and_then(|d| d.as_str()) {
                            return decode_base64_data(data);
                        }
                    }
                }
            }
        }
    }

    Err("Gemini completó la solicitud pero no devolvió datos de imagen legibles.".to_string())
}

use pdfium_render::prelude::*;
use std::fs;
use std::path::PathBuf;

use gst::prelude::*;
use gstreamer as gst;
use gstreamer_app as gst_app;
use gstreamer_video as gst_video;
slint::include_modules!();

// ---------------------------------------------------------------------------
// Estructuras de datos
// ---------------------------------------------------------------------------
struct CantoDB {
    pub id: i32,
    pub titulo: String,
}
struct DiapositivaDB {
    pub orden: i32,
    pub texto: String,
}
struct LibroBibliaDB {
    pub id: i32,
    pub nombre: String,
    pub capitulos: i32,
}
#[derive(Clone)]
struct VersiculoDB {
    pub versiculo: i32,
    pub texto: String,
}
#[derive(Clone)]
struct VersionInfo {
    pub id: i32,
    pub sigla: String,
    pub nombre_completo: String,
    pub prioridad: i32,
}
#[derive(Hash, Eq, PartialEq, Clone, Debug)]
struct CacheKey {
    version_id: i32,
    libro_numero: i32,
    capitulo: i32,
}

const NOMBRES_LIBROS: [&str; 66] = [
    "Génesis",
    "Éxodo",
    "Levítico",
    "Números",
    "Deuteronomio",
    "Josué",
    "Jueces",
    "Rut",
    "1 Samuel",
    "2 Samuel",
    "1 Reyes",
    "2 Reyes",
    "1 Crónicas",
    "2 Crónicas",
    "Esdras",
    "Nehemías",
    "Ester",
    "Job",
    "Salmos",
    "Proverbios",
    "Eclesiastés",
    "Cantares",
    "Isaías",
    "Jeremías",
    "Lamentaciones",
    "Ezequiel",
    "Daniel",
    "Oseas",
    "Joel",
    "Amós",
    "Abdías",
    "Jonás",
    "Miqueas",
    "Nahúm",
    "Habacuc",
    "Sofonías",
    "Hageo",
    "Zacarías",
    "Malaquías",
    "Mateo",
    "Marcos",
    "Lucas",
    "Juan",
    "Hechos",
    "Romanos",
    "1 Corintios",
    "2 Corintios",
    "Gálatas",
    "Efesios",
    "Filipenses",
    "Colosenses",
    "1 Tesalonicenses",
    "2 Tesalonicenses",
    "1 Timoteo",
    "2 Timoteo",
    "Tito",
    "Filemón",
    "Hebreos",
    "Santiago",
    "1 Pedro",
    "2 Pedro",
    "1 Juan",
    "2 Juan",
    "3 Juan",
    "Judas",
    "Apocalipsis",
];

// ---------------------------------------------------------------------------
// OPT-1: Regex estáticas — se compilan UNA SOLA VEZ en toda la ejecución.
//        En el E1-6015, compilar una regex cada pulsación de teclado costaba
//        varios milisegundos de CPU; ahora es cero.
// ---------------------------------------------------------------------------
static RE_BUSQUEDA: LazyLock<Regex> =
    // Acepta "juan 3", "juan 3 16" y "juan 3:16" (con o sin espacios junto a ':').
    LazyLock::new(|| Regex::new(r"^\s*(.*?)\s+(\d+)(?:(?:\s*:\s*|\s+)(\d+))?\s*$").unwrap());
static RE_FAV: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"^(.*?)\s+(\d+)\s*[: ]\s*(\d+)$").unwrap());

// ---------------------------------------------------------------------------
// OPT-2: Tabla de nombres normalizados pre-calculada.
//        `buscar_libro_inteligente` se llama en cada keystroke; antes normalizaba
//        los 66 nombres cada vez (66 allocations). Ahora es una búsqueda pura.
// ---------------------------------------------------------------------------
static LIBROS_NORMALIZADOS: LazyLock<Vec<String>> =
    LazyLock::new(|| NOMBRES_LIBROS.iter().map(|n| normalizar(n)).collect());

// ---------------------------------------------------------------------------
// Detección adaptativa de hardware — un solo punto de verdad.
// Se calcula UNA vez (LazyLock) y se reutiliza en toda la app: resolución de
// miniaturas, resolución de páginas PDF/PPTX, tamaño de cachés, etc.
// Nivel 1 = equipos débiles (Celeron B815, AMD E1-6015, 1-2 núcleos)
// Nivel 2 = gama media (3-4 núcleos)
// Nivel 3 = equipos modernos (5+ núcleos, i5/i7/i9, Ryzen)
// ---------------------------------------------------------------------------
static NIVEL_HARDWARE: LazyLock<u8> = LazyLock::new(|| {
    let nucleos = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(2);
    match nucleos {
        0..=2 => 1,
        3..=4 => 2,
        _ => 3,
    }
});

/// Detecta, UNA SOLA VEZ al arrancar, qué decodificador de video acelerado
/// por hardware está disponible en este sistema específico. Se probó una
/// lista de candidatos conocidos, en orden de preferencia:
///   - Linux con Intel/AMD: VA-API (vaapih264dec / vah264dec según versión)
///   - Linux con NVIDIA: NVDEC (nvh264dec)
///   - Windows: Direct3D11 (d3d11h264dec)
///   - macOS: VideoToolbox (vtdec) — por si algún día se porta
/// Si ninguno existe, devuelve None y el pipeline cae a decodificación por
/// software automáticamente (comportamiento actual, sin cambios).
static DECODIFICADOR_HW: LazyLock<Option<String>> = LazyLock::new(|| {
    let candidatos = [
        "vah264dec",    // VA-API moderno (GStreamer 1.20+)
        "vaapih264dec", // VA-API clásico (nombre anterior)
        "nvh264dec",    // NVIDIA NVDEC
        "d3d11h264dec", // Windows Direct3D11
        "vtdec",        // macOS VideoToolbox
    ];

    for nombre in candidatos {
        if gst::ElementFactory::find(nombre).is_some() {
            println!("Decodificador acelerado por hardware detectado: {}", nombre);
            return Some(nombre.to_string());
        }
    }

    println!("No se detectó decodificador acelerado; se usará decodificación por software.");
    None
});

/// Resolución de miniaturas (galería de imágenes/multimedia).
fn resolucion_miniatura() -> u32 {
    memory_policy::THUMBNAIL_SIZE
}

fn resolucion_fondo_proyeccion() -> u32 {
    match *NIVEL_HARDWARE {
        1 => 1280,
        2 => 1600,
        _ => 1920,
    }
}

/// Ancho de renderizado para páginas de PDF/PPTX importadas.
fn resolucion_pdf() -> i32 {
    match *NIVEL_HARDWARE {
        1 => 1280,
        2 => 1600,
        _ => 1920,
    }
}

/// Tamaño del LRU cache de capítulos bíblicos.
fn tamano_cache_capitulos() -> usize {
    match *NIVEL_HARDWARE {
        1 => 100,
        2 => 200,
        _ => 400,
    }
}

/// Límite máximo de imágenes en memoria para no desbordar RAM.
// ---------------------------------------------------------------------------
// Funciones de utilidad — #[inline] en hot-paths cortos
// ---------------------------------------------------------------------------
#[inline]
fn trim(s: &str) -> String {
    s.trim().to_string()
}

fn normalizar(texto: &str) -> String {
    texto
        .chars()
        // Tildes separadas de su letra (texto pegado desde macOS o algunos PDF).
        .filter(|c| !('\u{300}'..='\u{36f}').contains(c))
        .map(|c| match c {
            'á' | 'Á' | 'à' | 'À' => 'a',
            'é' | 'É' | 'è' | 'È' => 'e',
            'í' | 'Í' | 'ì' | 'Ì' => 'i',
            'ó' | 'Ó' | 'ò' | 'Ò' => 'o',
            'ú' | 'Ú' | 'ù' | 'Ù' | 'ü' | 'Ü' => 'u',
            'ñ' | 'Ñ' => 'n',
            _ => c.to_ascii_lowercase(),
        })
        .collect()
}

#[inline]
fn color_a_hex(c: slint::Color) -> String {
    format!("#{:02x}{:02x}{:02x}", c.red(), c.green(), c.blue())
}

/// Código QR listo para mostrar; vacío si el enlace no cabe.
pub(crate) fn imagen_qr(enlace: &str) -> slint::Image {
    let Some(codigo) = qr::Qr::nuevo(enlace) else {
        return slint::Image::default();
    };
    let (lado, grises) = codigo.pixeles(6);
    let rgb: Vec<u8> = grises.into_iter().flat_map(|g| [g; 3]).collect();
    slint::Image::from_rgb8(SharedPixelBuffer::clone_from_slice(
        &rgb,
        lado as u32,
        lado as u32,
    ))
}

/// Abre la dirección en una ventana propia, sin barra de direcciones ni pestañas.
/// Devuelve false si no hay un navegador que lo permita: entonces se usa el normal.
fn abrir_como_ventana(url: &str) -> bool {
    let mut programas: Vec<PathBuf> = Vec::new();
    if cfg!(target_os = "windows") {
        for variable in ["ProgramFiles(x86)", "ProgramFiles", "LOCALAPPDATA"] {
            if let Some(base) = std::env::var_os(variable).map(PathBuf::from) {
                programas.push(base.join(r"Microsoft\Edge\Application\msedge.exe"));
                programas.push(base.join(r"Google\Chrome\Application\chrome.exe"));
            }
        }
        programas.retain(|p| p.is_file());
    } else {
        programas.extend(
            [
                "google-chrome",
                "chromium",
                "chromium-browser",
                "microsoft-edge",
                "brave-browser",
            ]
            .map(PathBuf::from),
        );
    }
    programas.iter().any(|programa| {
        let proceso = std::process::Command::new(programa)
            .arg(format!("--app={url}"))
            .arg("--window-size=1360,860")
            .stdin(std::process::Stdio::null())
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .spawn();
        match proceso {
            Ok(mut hijo) => {
                // Se espera aparte para no dejar procesos zombis en Linux.
                thread::spawn(move || hijo.wait());
                true
            }
            Err(_) => false,
        }
    })
}

fn content_type_desde_extension(path: &str) -> &'static str {
    let ext = std::path::Path::new(path)
        .extension()
        .and_then(|e| e.to_str())
        .unwrap_or("")
        .to_lowercase();
    match ext.as_str() {
        "png" => "image/png",
        "webp" => "image/webp",
        "gif" => "image/gif",
        _ => "image/jpeg",
    }
}

// OPT-2 aplicado: cero allocations por búsqueda de libro
fn buscar_libro_inteligente(query: &str) -> Option<(i32, String)> {
    let q = normalizar(&trim(query));
    if q.is_empty() {
        return None;
    }
    for (i, norm) in LIBROS_NORMALIZADOS.iter().enumerate() {
        if norm.starts_with(&q) {
            return Some(((i + 1) as i32, NOMBRES_LIBROS[i].to_string()));
        }
    }
    None
}

/// Nombre del libro dentro de una búsqueda: "Juan 3:16" -> "juan", "1 ju" -> "1 ju".
fn libro_de_busqueda(busqueda: &str) -> String {
    let normalizada = normalizar(busqueda.trim());
    let libro =
        normalizada.trim_end_matches(|c: char| c.is_ascii_digit() || c == ':' || c.is_whitespace());
    // Con solo un número ("1") se buscan los libros numerados.
    if libro.is_empty() {
        normalizada
    } else {
        libro.to_string()
    }
}

/// "j" encuentra Josué, Juan y también 1 Juan: el número inicial es opcional.
fn libro_coincide(nombre: &str, busqueda: &str) -> bool {
    let buscado = libro_de_busqueda(busqueda);
    let nombre = normalizar(nombre);
    nombre.starts_with(&buscado)
        || nombre
            .trim_start_matches(|c: char| c.is_ascii_digit() || c.is_whitespace())
            .starts_with(&buscado)
}

#[inline]
fn calcular_font_size_tarjeta(texto: &str) -> f32 {
    let len = texto.chars().count() as f32;
    if len == 0.0 {
        return 18.0;
    }
    let lineas = texto.lines().count() as f32;
    let estimado = 350.0 / (len.sqrt() * 1.5 + lineas * 4.0);
    estimado.clamp(9.0, 22.0)
}

fn diapositiva_a_ui(d: &DiapositivaDB) -> DiapositivaUI {
    DiapositivaUI {
        orden: SharedString::from(d.orden.to_string()),
        texto: SharedString::from(d.texto.as_str()),
        font_size: calcular_font_size_tarjeta(&d.texto),
        favorito: false,
    }
}

fn versiculo_a_ui_fav(
    v: &VersiculoDB,
    fav_refs: &std::collections::HashSet<String>,
    libro_cap: &str,
) -> DiapositivaUI {
    let referencia1 = format!("{}:{}", libro_cap, v.versiculo);
    let referencia2 = format!("{} {}", libro_cap, v.versiculo);
    let is_fav = fav_refs.contains(&referencia1) || fav_refs.contains(&referencia2);
    DiapositivaUI {
        orden: SharedString::from(v.versiculo.to_string()),
        texto: SharedString::from(v.texto.as_str()),
        font_size: calcular_font_size_tarjeta(&v.texto),
        favorito: is_fav,
    }
}

// ---------------------------------------------------------------------------
// OPT-7: Caché de imágenes global para evitar releer disco (lento en E1-6015)
// ---------------------------------------------------------------------------
fn load_image_cached(
    cache: &Arc<Mutex<memory_policy::ImageCache>>,
    path: &str,
) -> Option<slint::Image> {
    {
        let mut lock = cache.lock().unwrap();
        if let Some(img) = lock.get(path) {
            return Some(img.clone());
        }
    }
    let tam = resolucion_miniatura();
    let thumb = image::open(path).ok()?.thumbnail(tam, tam).into_rgba8();
    let (w, h) = (thumb.width(), thumb.height());
    let mut pixel_buffer = SharedPixelBuffer::<slint::Rgba8Pixel>::new(w, h);
    pixel_buffer
        .make_mut_bytes()
        .copy_from_slice(thumb.as_raw());
    let img = slint::Image::from_rgba8(pixel_buffer);

    let mut lock = cache.lock().unwrap();
    lock.insert(path.to_string(), img.clone());
    Some(img)
}

fn load_image_fondo_cached(
    cache: &Arc<Mutex<memory_policy::ImageCache>>,
    path: &str,
) -> Option<slint::Image> {
    {
        let mut lock = cache.lock().unwrap();
        if let Some(img) = lock.get(path) {
            return Some(img.clone());
        }
    }
    let tam = resolucion_fondo_proyeccion();
    let thumb = image::open(path).ok()?.thumbnail(tam, tam).into_rgba8();
    let (w, h) = (thumb.width(), thumb.height());
    let mut pixel_buffer = SharedPixelBuffer::<slint::Rgba8Pixel>::new(w, h);
    pixel_buffer
        .make_mut_bytes()
        .copy_from_slice(thumb.as_raw());
    let img = slint::Image::from_rgba8(pixel_buffer);

    let mut lock = cache.lock().unwrap();
    lock.insert(path.to_string(), img.clone());
    Some(img)
}

/// Imagen a resolución completa y sin caché: solo vive mientras se proyecta.
fn cargar_imagen_completa(path: &str) -> Option<slint::Image> {
    let imagen = image::open(path).ok()?.into_rgba8();
    let pixeles =
        SharedPixelBuffer::clone_from_slice(imagen.as_raw(), imagen.width(), imagen.height());
    Some(slint::Image::from_rgba8(pixeles))
}

/// Caché independiente por resolución para las previsualizaciones de imágenes.
fn load_image_preview_cached(
    cache: &Arc<Mutex<memory_policy::ImageCache>>,
    path: &str,
    height: u32,
) -> Option<slint::Image> {
    let key = format!("preview:{height}:{path}");
    {
        let mut lock = cache.lock().unwrap();
        if let Some(img) = lock.get(&key) {
            return Some(img.clone());
        }
    }
    let source = image::open(path).ok()?;
    let (width, height) = preview_resolution::dimensions(source.width(), source.height(), height);
    let thumb = if (width, height) == (source.width(), source.height()) {
        source
    } else {
        source.resize_exact(width, height, image::imageops::FilterType::Triangle)
    }
    .into_rgba8();
    let (w, h) = (thumb.width(), thumb.height());
    let mut pixel_buffer = SharedPixelBuffer::<slint::Rgba8Pixel>::new(w, h);
    pixel_buffer
        .make_mut_bytes()
        .copy_from_slice(thumb.as_raw());
    let img = slint::Image::from_rgba8(pixel_buffer);

    let mut lock = cache.lock().unwrap();
    lock.insert(key, img.clone());
    Some(img)
}

/// Decodifica en paralelo (usando todos los núcleos disponibles) los
/// thumbnails de una lista de rutas. Devuelve, en el mismo orden, los bytes
/// RGBA crudos — NO crea slint::Image aquí porque ese tipo no es Send y no
/// puede construirse dentro de los hilos de trabajo de rayon.
fn decodificar_miniaturas_paralelo(paths: &[String]) -> Vec<Option<(u32, u32, Vec<u8>)>> {
    let tam = resolucion_miniatura();
    paths
        .par_iter()
        .map(|p| {
            image::open(p).ok().map(|decoded| {
                let thumb = decoded.thumbnail(tam, tam).into_rgba8();
                let (w, h) = (thumb.width(), thumb.height());
                (w, h, thumb.into_raw())
            })
        })
        .collect()
}

/// Decodifica galerías en lotes pequeños: las miniaturas se guardan en el
/// modelo, pero las imágenes originales y los buffers temporales no se acumulan.
fn load_gallery_images(
    cache: &Arc<Mutex<memory_policy::ImageCache>>,
    paths: &[String],
) -> Vec<Option<slint::Image>> {
    load_gallery_images_reusing(cache, paths, &HashMap::new())
}

fn load_gallery_images_reusing(
    cache: &Arc<Mutex<memory_policy::ImageCache>>,
    paths: &[String],
    existing: &HashMap<String, slint::Image>,
) -> Vec<Option<slint::Image>> {
    let mut result = Vec::with_capacity(paths.len());
    for chunk in paths.chunks(2) {
        let mut images: HashMap<String, slint::Image> = {
            let mut cache = cache.lock().unwrap();
            chunk
                .iter()
                .filter_map(|path| {
                    existing
                        .get(path)
                        .filter(|image| image.size().width > 0)
                        .cloned()
                        .or_else(|| cache.get(path).cloned())
                        .map(|image| (path.clone(), image))
                })
                .collect()
        };
        let missing: Vec<String> = chunk
            .iter()
            .filter(|path| !images.contains_key(*path))
            .cloned()
            .collect();
        for (path, decoded) in missing
            .iter()
            .zip(decodificar_miniaturas_paralelo(&missing))
        {
            if let Some((width, height, raw)) = decoded {
                let mut pixels = SharedPixelBuffer::<slint::Rgba8Pixel>::new(width, height);
                pixels.make_mut_bytes().copy_from_slice(&raw);
                let image = slint::Image::from_rgba8(pixels);
                cache.lock().unwrap().insert(path.clone(), image.clone());
                images.insert(path.clone(), image);
            }
        }
        result.extend(chunk.iter().map(|path| images.get(path).cloned()));
    }
    result
}

/// Verifica si un archivo sigue existiendo en disco. Úsalo SIEMPRE antes de
/// proyectar/abrir un archivo de la biblioteca, porque el usuario pudo haber
/// movido/borrado el archivo original desde fuera de la app.
fn archivo_existe(path: &str) -> bool {
    std::path::Path::new(path).exists()
}

/// Extrae UN SOLO frame de un video usando GStreamer y lo reduce a una
/// miniatura pequeña. No reproduce el archivo completo.
/// Extrae un frame de un video usando GStreamer, evitando el típico
/// frame negro/logo inicial. Prueba varios puntos de tiempo en orden
/// y se queda con el primero que no sea prácticamente negro.
fn generar_miniatura_video(ruta: &str, tam: u32) -> Option<image::DynamicImage> {
    if !archivo_existe(ruta) {
        return None;
    }
    let uri = gst::glib::filename_to_uri(media_path::ruta_absoluta(ruta), None).ok()?;

    let pipeline = gst::ElementFactory::make("playbin")
        .property("uri", &uri)
        .build()
        .ok()?;

    pipeline.set_property("mute", true);
    pipeline.set_property("volume", 0.0f64);

    let appsink = gst_app::AppSink::builder()
        .enable_last_sample(false)
        .max_buffers(1)
        .drop(true)
        .build();
    appsink.set_property("sync", false);
    let caps = gst::Caps::builder("video/x-raw")
        .field("format", "RGBA")
        .build();
    appsink.set_caps(Some(&caps));

    pipeline.set_property("video-sink", &appsink);

    if pipeline.set_state(gst::State::Paused).is_err() {
        let _ = pipeline.set_state(gst::State::Null);
        return None;
    }
    if pipeline.state(gst::ClockTime::from_seconds(5)).0.is_err() {
        let _ = pipeline.set_state(gst::State::Null);
        return None;
    }

    // Duración del video, para no pedir un seek más allá del final
    // (videos muy cortos se quedarían sin frame si pedimos 3s de uno de 1s).
    let duracion_ms = pipeline
        .query_duration::<gst::ClockTime>()
        .map(|d| d.mseconds())
        .unwrap_or(0);

    // Puntos de tiempo a intentar, en orden. Si el video es corto,
    // se filtran los que excedan su duración.
    let candidatos_ms: Vec<u64> = [1000u64, 2500, 500, 4000]
        .into_iter()
        .filter(|&ms| duracion_ms == 0 || ms < duracion_ms)
        .collect();
    let candidatos_ms = if candidatos_ms.is_empty() {
        vec![0]
    } else {
        candidatos_ms
    };

    let mut mejor: Option<image::DynamicImage> = None;

    for ms in candidatos_ms {
        let _ = pipeline.seek_simple(
            gst::SeekFlags::FLUSH | gst::SeekFlags::KEY_UNIT,
            gst::ClockTime::from_mseconds(ms),
        );
        let _ = pipeline.state(gst::ClockTime::from_seconds(5));

        let sample = appsink
            .pull_preroll()
            .ok()
            .or_else(|| appsink.pull_sample().ok());
        let candidato = sample.and_then(|s| {
            let buffer = s.buffer()?;
            let info = gst_video::VideoInfo::from_caps(s.caps()?).ok()?;
            let map = buffer.map_readable().ok()?;
            let img =
                image::RgbaImage::from_raw(info.width(), info.height(), map.as_slice().to_vec())?;
            Some(image::DynamicImage::ImageRgba8(img).thumbnail(tam, tam))
        });

        if let Some(img) = candidato {
            if !es_frame_casi_negro(&img) {
                mejor = Some(img);
                break; // encontramos uno bueno, no seguimos probando
            }
            if mejor.is_none() {
                mejor = Some(img); // guardamos como respaldo por si todos salen negros
            }
        }
    }

    let _ = pipeline.set_state(gst::State::Null);
    mejor
}

/// Heurística simple: calcula el brillo promedio de la miniatura y
/// decide si es "casi negro" (frame de introducción/fade típico).
fn es_frame_casi_negro(img: &image::DynamicImage) -> bool {
    let rgba = match img.as_rgba8() {
        Some(rgba) => std::borrow::Cow::Borrowed(rgba),
        None => std::borrow::Cow::Owned(img.to_rgba8()),
    };
    let pixels = rgba.pixels();
    let total = pixels.len().max(1);
    let suma: u64 = rgba
        .pixels()
        .map(|p| (p[0] as u64 + p[1] as u64 + p[2] as u64) / 3)
        .sum();
    let promedio = suma / total as u64;
    promedio < 15 // umbral: casi negro puro
}

/// Ruta en disco donde se guarda/lee la miniatura cacheada de un video.
fn ruta_thumb_video(ruta_video: &str, user_data_dir: &std::path::Path) -> PathBuf {
    use std::hash::{Hash, Hasher};
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    ruta_video.hash(&mut hasher);
    let dir = user_data_dir.join("video_thumbs");
    let _ = std::fs::create_dir_all(&dir);
    dir.join(format!("{:x}.jpg", hasher.finish()))
}

/// Construye la lista de VideoGaleriaItem para la UI, usando el caché
/// de imágenes si ya existe la miniatura, o un placeholder si aún no.
fn construir_video_gallery(
    paths: &[String],
    img_cache: &Arc<Mutex<memory_policy::ImageCache>>,
) -> Vec<VideoGaleriaItem> {
    paths
        .iter()
        .map(|p| {
            let nombre = std::path::Path::new(p)
                .file_name()
                .unwrap_or_default()
                .to_string_lossy()
                .to_string();
            let img = img_cache
                .lock()
                .unwrap()
                .get(p)
                .cloned()
                .unwrap_or_else(|| {
                    let buf = SharedPixelBuffer::<slint::Rgba8Pixel>::new(92, 64);
                    slint::Image::from_rgba8(buf)
                });
            VideoGaleriaItem {
                nombre: SharedString::from(nombre),
                path: SharedString::from(p.as_str()),
                img,
            }
        })
        .collect()
}

/// Devuelve la miniatura del video, usando caché en disco si ya existe.
fn obtener_o_crear_miniatura_video(
    ruta_video: &str,
    user_data_dir: &std::path::Path,
    tam: u32,
) -> Option<image::DynamicImage> {
    let thumb_path = ruta_thumb_video(ruta_video, user_data_dir);
    if thumb_path.exists() {
        return image::open(&thumb_path).ok();
    }
    // La de los videos por enlace se guarda al agregarlos.
    if video_web::es_enlace(ruta_video) {
        return None;
    }
    let img = generar_miniatura_video(ruta_video, tam)?;
    let _ = img.save(&thumb_path);
    Some(img)
}

/// Actualiza ambas listas conservando el orden en que se agregaron los favoritos.
fn actualizar_favoritos(ui: &AppWindow, favoritos: Vec<FavoritoItem>) {
    let cantos: Vec<_> = favoritos
        .iter()
        .filter(|fav| fav.tipo == "canto")
        .cloned()
        .collect();
    let biblia: Vec<_> = favoritos
        .iter()
        .filter(|fav| fav.tipo == "versiculo")
        .cloned()
        .collect();
    ui.set_favoritos_cantos(ModelRc::from(Rc::new(VecModel::from(cantos))));
    ui.set_favoritos_biblia(ModelRc::from(Rc::new(VecModel::from(biblia))));
    ui.set_favoritos(ModelRc::from(Rc::new(VecModel::from(favoritos))));
}

/// Muestra un aviso breve (3s) en el banner inferior de la UI.
/// Letra sin tildes, signos ni saltos, para reconocer un canto ya guardado.
fn huella_texto(texto: &str) -> String {
    normalizar(texto)
        .split(|c: char| !c.is_alphanumeric())
        .filter(|palabra| !palabra.is_empty())
        .collect::<Vec<_>>()
        .join(" ")
}

#[derive(Default, Debug, PartialEq)]
struct ResumenImportacion {
    nuevos: usize,
    /// De los nuevos, los que entraron como «Título (EasyWorship)».
    renombrados: usize,
    repetidos: usize,
    sin_letra: usize,
}

impl ResumenImportacion {
    fn mensaje(&self) -> String {
        let mut texto = format!("EasyWorship: {} cantos importados", self.nuevos);
        if self.renombrados > 0 {
            texto += &format!(
                " ({} con «(EasyWorship)» porque ya tenías ese título con otra letra)",
                self.renombrados
            );
        }
        if self.repetidos > 0 {
            texto += &format!(". {} ya los tenías", self.repetidos);
        }
        if self.sin_letra > 0 {
            texto += &format!(". {} sin letra, omitidos", self.sin_letra);
        }
        texto + "."
    }
}

fn mostrar_aviso(ui_weak: &slint::Weak<AppWindow>, mensaje: &str) {
    if let Some(ui) = ui_weak.upgrade() {
        ui.set_aviso_mensaje(SharedString::from(mensaje));
    }
    let ui_t = ui_weak.clone();
    slint::Timer::single_shot(std::time::Duration::from_secs(3), move || {
        if let Some(ui) = ui_t.upgrade() {
            ui.set_aviso_mensaje(SharedString::from(""));
        }
    });
}

// ---------------------------------------------------------------------------
// AppState — DB + caché de capítulos con LRU acotado
// ---------------------------------------------------------------------------
struct AppState {
    cantos_db: Connection,
    biblias_db: Connection,
    versiones: Vec<VersionInfo>,
    current_version_id: i32,
    chapter_cache: LruCache<CacheKey, Vec<VersiculoDB>>,
    biblias_image_paths: Vec<String>,
    cantos_image_paths: Vec<String>,
    biblias_video_paths: Vec<String>,
    cantos_video_paths: Vec<String>,
    user_data_dir: std::path::PathBuf, // ← nuevo
}

impl AppState {
    fn new() -> std::result::Result<Self, Box<dyn std::error::Error>> {
        // 1. Determinar las rutas de forma inteligente
        //
        // PRINCIPIO UNIFICADO (Windows y Linux):
        //   - system_data_dir: carpeta de INSTALACIÓN (solo lectura), junto al .exe
        //     o en /usr/share — aquí viven las bases de datos "semilla" originales.
        //   - user_data_dir: carpeta de DATOS DEL USUARIO (lectura/escritura),
        //     SIEMPRE fuera de la carpeta de instalación. Clave en Windows: si se
        //     instaló en "C:\Program Files\...", esa carpeta está protegida y
        //     escribir ahí sin admin falla. Por eso usamos ProjectDirs también en
        //     Windows, que resuelve a una carpeta 100% del usuario, sin admin:
        //     C:\Users\<usuario>\AppData\Roaming\Arbasante\EasyPresenter\data
        let development_data_dir = std::env::current_dir().ok().and_then(|directory| {
            data_paths::development_data_dir(&directory, cfg!(debug_assertions))
        });
        let (user_data_dir, system_data_dir) = if let Some(base) = development_data_dir {
            // Solo una compilación de desarrollo ejecutada desde el repositorio usa datos locales.
            (base.clone(), base)
        } else {
            let proj_dirs = ProjectDirs::from("com", "Arbasante", "EasyPresenter")
                .expect("No se pudo encontrar el directorio del usuario");
            let user_dir = proj_dirs.data_dir().to_path_buf();

            let sys_dir = if cfg!(target_os = "windows") {
                //  WINDOWS: los datos "semilla" de instalación viven junto al .exe
                let mut path =
                    std::env::current_exe().unwrap_or_else(|_| std::path::PathBuf::from("."));
                path.pop();
                path.join("data")
            } else if let Ok(appdir) = std::env::var("APPDIR") {
                //  LINUX (AppImage): $APPDIR apunta a la raíz del bundle
                std::path::PathBuf::from(appdir).join("usr/share/readyshow/data")
            } else {
                //  LINUX (.deb): datos "semilla" de instalación
                std::path::PathBuf::from("/usr/share/readyshow/data")
            };

            let sys_dir = match std::env::current_exe() {
                Ok(executable) => data_paths::seed_data_dir(sys_dir, &executable),
                Err(_) => sys_dir,
            };
            (user_dir, sys_dir)
        };

        println!(" DIRECTORIO DE BASES DE DATOS: {:?}", user_data_dir);

        // 2. Crear la carpeta si no existe
        std::fs::create_dir_all(&user_data_dir)?;

        let cantos_path = user_data_dir.join("cantos.db");
        let biblias_path = user_data_dir.join("biblias.db");

        // Copiar semillas solo cuando falta el archivo. Nunca reemplazar bases existentes.
        online_backup::prepare_local_file(&cantos_path, &system_data_dir.join("cantos.db"))?;
        let biblias_seed = system_data_dir.join("biblias.db");
        if biblias_path.try_exists()? || biblias_seed.try_exists()? {
            online_backup::prepare_local_file(&biblias_path, &biblias_seed)?;
        } else {
            bible_seed::decompress_if_missing(
                &system_data_dir.join("biblias.db.gz"),
                &biblias_path,
            )?;
        }
        let flags = rusqlite::OpenFlags::SQLITE_OPEN_READ_WRITE;
        let mut cantos_db = Connection::open_with_flags(&cantos_path, flags)?;
        let mut biblias_db = Connection::open_with_flags(&biblias_path, flags)?;
        memory_policy::configure_sqlite(&cantos_db)?;
        memory_policy::configure_sqlite(&biblias_db)?;
        for (path, conn) in [(&cantos_path, &cantos_db), (&biblias_path, &biblias_db)] {
            if !verificar_integridad_db(conn) {
                return Err(format!("La base de datos {:?} no pasó la verificación de integridad; se conserva sin reemplazarla.", path).into());
            }
        }

        // WAL conserva la fluidez de las lecturas con las cachés de memoria acotadas.
        cantos_db.execute_batch(
            "
            PRAGMA journal_mode = WAL;
            PRAGMA synchronous = NORMAL;
            PRAGMA busy_timeout = 5000;
        ",
        )?;
        biblias_db.execute_batch(
            "
            PRAGMA journal_mode = WAL;
            PRAGMA synchronous = NORMAL;
            PRAGMA busy_timeout = 5000;
        ",
        )?;
        cantos_db.set_prepared_statement_cache_capacity(64);
        biblias_db.set_prepared_statement_cache_capacity(64);

        online_backup::migrate(&mut cantos_db, online_backup::Dataset::Cantos)?;
        online_backup::migrate(&mut biblias_db, online_backup::Dataset::Biblias)?;
        cantos_db.execute_batch("CREATE INDEX IF NOT EXISTS idx_diapositivas_canto ON diapositivas(canto_id, orden);
            CREATE INDEX IF NOT EXISTS idx_favoritos_lookup ON favoritos(tipo, ref_id);
            CREATE INDEX IF NOT EXISTS idx_favoritos_ref ON favoritos(tipo, referencia);")?;

        let mut state = Self {
            cantos_db,
            biblias_db,
            versiones: Vec::new(),
            current_version_id: 1,
            chapter_cache: LruCache::new(
                std::num::NonZeroUsize::new(tamano_cache_capitulos()).unwrap(),
            ),
            biblias_image_paths: Vec::new(),
            cantos_image_paths: Vec::new(),
            biblias_video_paths: Vec::new(),
            cantos_video_paths: Vec::new(),
            user_data_dir: user_data_dir.clone(),
        };
        state.procesar_versiones();
        state.cantos_db.execute_batch("PRAGMA shrink_memory;")?;
        state.biblias_db.execute_batch("PRAGMA shrink_memory;")?;
        Ok(state)
    }

    fn procesar_versiones(&mut self) {
        // OPT-1: prepare_cached — el statement se guarda en el pool interno de rusqlite
        let mut stmt = self
            .biblias_db
            .prepare_cached("SELECT id, nombre FROM versiones")
            .unwrap();
        let iter = stmt
            .query_map([], |row| {
                Ok((row.get::<_, i32>(0)?, row.get::<_, String>(1)?))
            })
            .unwrap();
        for item in iter.filter_map(Result::ok) {
            let (id, nombre_bd) = item;
            let (sigla, nombre_comp, prioridad) = match nombre_bd.as_str() {
                "ReinaValera1960" => ("RVR", "Reina Valera 1960", 0),
                "NuevaVersiónInternacional" => ("NVI", "Nueva Versión Internacional", 1),
                "NuevaTraduccionViviente" => ("NTV", "Nueva Traducción Viviente", 2),
                "BibliaDeLasAméricas" => ("LBLA", "La Biblia de las Américas", 3),
                "NuevaBibliadelasAméricas" => ("NBLA", "Nueva Biblia de las Américas", 4),
                "TraduccionLenguajeActual" => ("TLA", "Traducción en Lenguaje Actual", 5),
                "DiosHablaHoy" => ("DHH", "Dios Habla Hoy", 6),
                "LaPalabra" => ("BLP", "La Palabra", 7),
                "TraduccionInterconfesionalVersionHispanoamericana" => {
                    ("TIVH", "Trad. Interconfesional Hispanoamericana", 8)
                }
                "BibliaTextual" => ("BTX", "Biblia Textual", 9),
                "BibliaJubileo" => ("JUB", "Biblia del Jubileo", 10),
                "BibliadelOso1573" => ("OSO", "Biblia del Oso 1573", 11),
                "ReinaValeraAntigua" => ("RVA", "Reina Valera Antigua", 12),
                _ => ("", nombre_bd.as_str(), 999),
            };
            let sigla_final = if sigla.is_empty() {
                // Por caracteres: cortar por bytes fallaba con nombres como "Católica".
                nombre_comp
                    .chars()
                    .take(4)
                    .collect::<String>()
                    .to_uppercase()
            } else {
                sigla.to_string()
            };
            self.versiones.push(VersionInfo {
                id,
                sigla: sigla_final,
                nombre_completo: nombre_comp.to_string(),
                prioridad,
            });
        }
        self.versiones.sort_by_key(|v| v.prioridad);
        if !self.versiones.is_empty() {
            self.current_version_id = self.versiones[0].id;
        }
    }

    fn set_version_by_name(&mut self, name: &str) -> String {
        if let Some(v) = self.versiones.iter().find(|v| v.nombre_completo == name) {
            self.current_version_id = v.id;
            return v.nombre_completo.clone();
        }
        String::new()
    }

    fn get_sigla_actual(&self) -> String {
        self.versiones
            .iter()
            .find(|v| v.id == self.current_version_id)
            .map(|v| v.sigla.clone())
            .unwrap_or_default()
    }

    fn get_libros_biblia(&self) -> Vec<LibroBibliaDB> {
        let mut stmt = self
            .biblias_db
            .prepare_cached(
                "SELECT libro_numero, libro_nombre, MAX(capitulo) \
             FROM versiculos WHERE version_id = ? \
             GROUP BY libro_numero ORDER BY libro_numero",
            )
            .unwrap();
        stmt.query_map([self.current_version_id], |row| {
            Ok(LibroBibliaDB {
                id: row.get(0)?,
                nombre: row.get(1)?,
                capitulos: row.get(2)?,
            })
        })
        .unwrap()
        .filter_map(Result::ok)
        .collect()
    }

    fn get_capitulo(&mut self, libro_numero: i32, capitulo: i32) -> Vec<VersiculoDB> {
        let key = CacheKey {
            version_id: self.current_version_id,
            libro_numero,
            capitulo,
        };
        if let Some(cached) = self.chapter_cache.get(&key) {
            return cached.clone();
        }
        let mut stmt = self
            .biblias_db
            .prepare_cached(
                "SELECT versiculo, texto FROM versiculos \
             WHERE version_id = ? AND libro_numero = ? AND capitulo = ? \
             ORDER BY versiculo",
            )
            .unwrap();
        let lista: Vec<VersiculoDB> = stmt
            .query_map([self.current_version_id, libro_numero, capitulo], |row| {
                Ok(VersiculoDB {
                    versiculo: row.get(0)?,
                    texto: row.get(1)?,
                })
            })
            .unwrap()
            .filter_map(Result::ok)
            .collect();
        self.chapter_cache.put(key, lista.clone());
        lista
    }

    fn get_all_cantos(&self) -> Vec<CantoDB> {
        let mut stmt = self
            .cantos_db
            .prepare_cached("SELECT id, titulo FROM cantos ORDER BY titulo")
            .unwrap();
        stmt.query_map([], |row| {
            Ok(CantoDB {
                id: row.get(0)?,
                titulo: row.get(1)?,
            })
        })
        .unwrap()
        .filter_map(Result::ok)
        .collect()
    }

    /// Ignora tildes y mayúsculas, algo que LIKE de SQLite no hace fuera de ASCII.
    fn get_cantos_filtrados(&self, busqueda: &str) -> Vec<CantoDB> {
        let busqueda = normalizar(busqueda.trim());
        let mut cantos = self.get_all_cantos();
        cantos.retain(|canto| normalizar(&canto.titulo).contains(&busqueda));
        cantos
    }

    fn get_canto_titulo(&self, id: i32) -> String {
        self.cantos_db
            .query_row("SELECT titulo FROM cantos WHERE id = ?", [id], |row| {
                row.get(0)
            })
            .unwrap_or_default()
    }

    fn get_canto_diapositivas(&self, id: i32) -> Vec<DiapositivaDB> {
        let mut stmt = self
            .cantos_db
            .prepare_cached(
                "SELECT orden, texto FROM diapositivas WHERE canto_id = ? ORDER BY orden",
            )
            .unwrap();
        stmt.query_map([id], |row| {
            Ok(DiapositivaDB {
                orden: row.get(0)?,
                texto: row.get(1)?,
            })
        })
        .unwrap()
        .filter_map(Result::ok)
        .collect()
    }

    fn insert_diapositivas_intern(&self, canto_id: i32, letra: &str) -> Result<()> {
        let mut stmt = self
            .cantos_db
            .prepare_cached("INSERT INTO diapositivas (canto_id, orden, texto) VALUES (?, ?, ?)")?;
        let estrofas = letra.split("\n\n").map(str::trim);
        for (orden, texto) in (1i32..).zip(estrofas.filter(|texto| !texto.is_empty())) {
            stmt.execute(rusqlite::params![canto_id, orden, texto])?;
        }
        Ok(())
    }

    /// Título y estrofas se guardan juntos o no se guarda nada: si algo falla, la
    /// transacción se revierte y el canto conserva su letra anterior.
    fn guardar_canto(&self, id: Option<i32>, titulo: &str, letra: &str) -> Result<()> {
        let tx = self.cantos_db.unchecked_transaction()?;
        let id = match id {
            Some(id) => {
                tx.execute(
                    "UPDATE cantos SET titulo = ? WHERE id = ?",
                    rusqlite::params![titulo, id],
                )?;
                tx.execute("DELETE FROM diapositivas WHERE canto_id = ?", [id])?;
                id
            }
            None => {
                tx.execute(
                    "INSERT INTO cantos (titulo, tono, categoria) VALUES (?, '', 'Personalizado')",
                    [titulo],
                )?;
                tx.last_insert_rowid() as i32
            }
        };
        self.insert_diapositivas_intern(id, letra)?;
        tx.commit()
    }

    /// Añade los cantos de EasyWorship sin tocar los existentes: o entran todos o ninguno.
    fn importar_easyworship(
        &self,
        cantos: &[easyworship::CantoEw],
    ) -> Result<ResumenImportacion> {
        let mut existentes: HashMap<String, Vec<String>> = HashMap::new();
        for canto in self.get_all_cantos() {
            let letra: Vec<String> = self
                .get_canto_diapositivas(canto.id)
                .into_iter()
                .map(|d| d.texto)
                .collect();
            existentes
                .entry(huella_texto(&canto.titulo))
                .or_default()
                .push(huella_texto(&letra.join(" ")));
        }
        let mut resumen = ResumenImportacion::default();
        let tx = self.cantos_db.unchecked_transaction()?;
        for canto in cantos {
            if canto.letra.is_empty() {
                resumen.sin_letra += 1;
                continue;
            }
            let base = if canto.titulo.is_empty() {
                canto.letra.lines().next().unwrap_or_default()
            } else {
                &canto.titulo
            };
            let letra = huella_texto(&canto.letra);
            let ocupado = existentes.get(&huella_texto(base));
            let mut titulo = base.to_string();
            if ocupado.is_some() {
                titulo += " (EasyWorship)";
            }
            let clave = huella_texto(&titulo);
            if [ocupado, existentes.get(&clave)]
                .into_iter()
                .flatten()
                .any(|letras| letras.contains(&letra))
            {
                resumen.repetidos += 1;
                continue;
            }
            resumen.renombrados += usize::from(ocupado.is_some());
            tx.execute(
                "INSERT INTO cantos (titulo, tono, categoria) VALUES (?, '', 'EasyWorship')",
                [&titulo],
            )?;
            self.insert_diapositivas_intern(tx.last_insert_rowid() as i32, &canto.letra)?;
            existentes.entry(clave).or_default().push(letra);
            resumen.nuevos += 1;
        }
        tx.commit()?;
        Ok(resumen)
    }
    fn add_canto(&self, titulo: &str, letra: &str) -> bool {
        self.guardar_canto(None, titulo, letra)
            .inspect_err(|error| eprintln!("No se pudo insertar el canto '{titulo}': {error}"))
            .is_ok()
    }

    fn update_canto(&self, id: i32, titulo: &str, letra: &str) -> bool {
        self.guardar_canto(Some(id), titulo, letra)
            .inspect_err(|error| eprintln!("No se pudo actualizar el canto id={id}: {error}"))
            .is_ok()
    }

    fn delete_canto(&self, id: i32) {
        let resultado = (|| -> Result<()> {
            let tx = self.cantos_db.unchecked_transaction()?;
            tx.execute("DELETE FROM diapositivas WHERE canto_id = ?", [id])?;
            tx.execute("DELETE FROM cantos WHERE id = ?", [id])?;
            tx.commit()
        })();
        if let Err(error) = resultado {
            eprintln!("No se pudo eliminar el canto id={id}: {error}");
        }
    }

    // OPT-8: Consulta combinada — obtiene IDs de cantos favoritos Y todos los favoritos
    //        en una sola transacción lógica, reduciendo round-trips a SQLite.
    fn get_favoritos_ids_cantos(&self) -> std::collections::HashSet<i32> {
        let mut stmt = self
            .cantos_db
            .prepare_cached("SELECT ref_id FROM favoritos WHERE tipo='canto'")
            .unwrap();
        stmt.query_map([], |r| r.get::<_, i32>(0))
            .unwrap()
            .filter_map(Result::ok)
            .collect()
    }

    fn get_favoritos_refs_versiculos_actual(&self) -> std::collections::HashSet<String> {
        let sigla = self.get_sigla_actual();
        let vid = self.current_version_id;
        let mut stmt = self.cantos_db
            .prepare_cached("SELECT referencia FROM favoritos WHERE tipo='versiculo' AND (ref_id = ? OR version = ? OR (ref_id = 0 AND version = ''))")
            .unwrap();
        stmt.query_map(rusqlite::params![vid, sigla], |r| r.get::<_, String>(0))
            .unwrap()
            .filter_map(Result::ok)
            .collect()
    }

    fn get_all_favoritos(&self) -> Vec<FavoritoItem> {
        let mut stmt = self
            .cantos_db
            .prepare_cached(
                "SELECT tipo, ref_id, titulo, referencia, version FROM favoritos ORDER BY id ASC",
            )
            .unwrap();
        stmt.query_map([], |r| {
            let tipo: String = r.get(0)?;
            let ref_id: i32 = r.get(1)?;
            let titulo: String = r.get(2)?;
            let referencia: String = r.get(3)?;
            let mut version: String = r.get(4).unwrap_or_default();
            if tipo == "versiculo" && version.is_empty() {
                if ref_id > 0 {
                    if let Some(v) = self.versiones.iter().find(|v| v.id == ref_id) {
                        version = v.sigla.clone();
                    }
                }
                if version.is_empty() {
                    version = self.get_sigla_actual();
                    if version.is_empty() {
                        version = "RVR".to_string();
                    }
                }
            }
            Ok(FavoritoItem {
                tipo: SharedString::from(tipo),
                id: ref_id,
                titulo: SharedString::from(titulo),
                referencia: SharedString::from(referencia),
                version: SharedString::from(version),
            })
        })
        .unwrap()
        .filter_map(Result::ok)
        .collect()
    }

    fn toggle_favorito_canto(&self, id: i32, titulo: &str) {
        let exists: bool = self
            .cantos_db
            .query_row(
                "SELECT 1 FROM favoritos WHERE tipo='canto' AND ref_id=?",
                [id],
                |_| Ok(true),
            )
            .unwrap_or(false);
        if exists {
            self.cantos_db
                .execute(
                    "DELETE FROM favoritos WHERE tipo='canto' AND ref_id=?",
                    [id],
                )
                .unwrap();
        } else {
            self.cantos_db.execute(
                "INSERT INTO favoritos (tipo, ref_id, referencia, titulo, version) VALUES ('canto', ?, '', ?, '')",
                rusqlite::params![id, titulo],
            ).unwrap();
        }
    }

    fn toggle_favorito_versiculo(&self, referencia: &str, texto: &str) {
        let vid = self.current_version_id;
        let sigla = self.get_sigla_actual();
        let version_str = if !sigla.is_empty() {
            sigla
        } else {
            self.versiones
                .iter()
                .find(|v| v.id == vid)
                .map(|v| v.nombre_completo.clone())
                .unwrap_or_else(|| "BIBLIA".to_string())
        };

        let exists: bool = self.cantos_db
            .query_row(
                "SELECT 1 FROM favoritos WHERE tipo='versiculo' AND referencia=? AND (ref_id=? OR version=? OR (ref_id=0 AND version=''))",
                rusqlite::params![referencia, vid, version_str],
                |_| Ok(true)
            )
            .unwrap_or(false);
        if exists {
            self.cantos_db.execute(
                "DELETE FROM favoritos WHERE tipo='versiculo' AND referencia=? AND (ref_id=? OR version=? OR (ref_id=0 AND version=''))",
                rusqlite::params![referencia, vid, version_str]
            ).unwrap();
        } else {
            // Truncar a 60 chars sin iterar dos veces sobre el string
            let titulo: String = texto
                .char_indices()
                .take_while(|&(i, _)| i < 60)
                .map(|(_, c)| c)
                .collect();
            let titulo = if texto.len() > 60 {
                format!("{}…", titulo)
            } else {
                titulo
            };
            self.cantos_db.execute(
                "INSERT INTO favoritos (tipo, ref_id, referencia, titulo, version) VALUES ('versiculo', ?, ?, ?, ?)",
                rusqlite::params![vid, referencia, titulo, version_str],
            ).unwrap();
        }
    }

    fn eliminar_favorito_item(&self, ref_id: i32, tipo: &str, referencia: &str, version: &str) {
        if tipo == "canto" {
            let _ = self.cantos_db.execute(
                "DELETE FROM favoritos WHERE tipo='canto' AND ref_id=?",
                [ref_id],
            );
        } else {
            let _ = self.cantos_db.execute(
                "DELETE FROM favoritos WHERE tipo='versiculo' AND referencia=? AND (ref_id=? OR version=? OR (ref_id=0 AND version=''))",
                rusqlite::params![referencia, ref_id, version]
            );
        }
    }

    fn exportar_cantos_db(&self, dest_path: &std::path::Path) -> std::result::Result<(), String> {
        let _ = self
            .cantos_db
            .execute_batch("PRAGMA wal_checkpoint(TRUNCATE);");
        let cantos_path = self.user_data_dir.join("cantos.db");
        if !cantos_path.exists() {
            return Err("El archivo cantos.db no existe en la carpeta de datos.".to_string());
        }
        std::fs::copy(&cantos_path, dest_path)
            .map_err(|e| format!("No se pudo exportar la base de datos de cantos: {}", e))?;
        Ok(())
    }

    fn exportar_biblias_db(&self, dest_path: &std::path::Path) -> std::result::Result<(), String> {
        let _ = self
            .biblias_db
            .execute_batch("PRAGMA wal_checkpoint(TRUNCATE);");
        let biblias_path = self.user_data_dir.join("biblias.db");
        if !biblias_path.exists() {
            return Err("El archivo biblias.db no existe en la carpeta de datos.".to_string());
        }
        std::fs::copy(&biblias_path, dest_path)
            .map_err(|e| format!("No se pudo exportar la base de datos de biblias: {}", e))?;
        Ok(())
    }

    fn importar_cantos_db(
        &mut self,
        src_path: &std::path::Path,
    ) -> std::result::Result<(), String> {
        if !src_path.exists() {
            return Err("El archivo seleccionado no existe.".to_string());
        }

        // 1. Abrir temporalmente para verificar integridad y esquema
        let temp_conn = Connection::open_with_flags(
            src_path,
            rusqlite::OpenFlags::SQLITE_OPEN_READ_WRITE | rusqlite::OpenFlags::SQLITE_OPEN_CREATE,
        )
        .map_err(|e| {
            format!(
                "No se pudo abrir el archivo como base de datos SQLite: {}",
                e
            )
        })?;

        if !verificar_integridad_db(&temp_conn) {
            return Err(
                "La base de datos está dañada (falló la verificación de integridad SQLite)."
                    .to_string(),
            );
        }

        // 2. Verificar tablas necesarias
        let tiene_cantos: bool = temp_conn
            .query_row(
                "SELECT 1 FROM sqlite_master WHERE type='table' AND name='cantos'",
                [],
                |_| Ok(true),
            )
            .unwrap_or(false);
        if !tiene_cantos {
            return Err(
                "El archivo no es una base de datos de cantos válida (falta la tabla 'cantos')."
                    .to_string(),
            );
        }

        let tiene_diapos: bool = temp_conn
            .query_row(
                "SELECT 1 FROM sqlite_master WHERE type='table' AND name='diapositivas'",
                [],
                |_| Ok(true),
            )
            .unwrap_or(false);
        if !tiene_diapos {
            return Err("El archivo no es una base de datos de cantos válida (falta la tabla 'diapositivas').".to_string());
        }

        // Verificar datos mínimos coherentes
        if !verificar_datos_cantos(&temp_conn) {
            return Err("La base de datos de cantos no contiene registros coherentes en las tablas de cantos o diapositivas.".to_string());
        }

        // 3. Crear tabla de favoritos si no existe
        temp_conn
            .execute_batch(
                "
            CREATE TABLE IF NOT EXISTS favoritos (
                id         INTEGER PRIMARY KEY AUTOINCREMENT,
                tipo       TEXT    NOT NULL DEFAULT 'canto',
                ref_id     INTEGER NOT NULL DEFAULT 0,
                referencia TEXT    NOT NULL DEFAULT '',
                titulo     TEXT    NOT NULL DEFAULT '',
                version    TEXT    NOT NULL DEFAULT ''
            );
        ",
            )
            .map_err(|e| format!("Error al preparar tabla de favoritos: {}", e))?;
        let _ = temp_conn.execute(
            "ALTER TABLE favoritos ADD COLUMN version TEXT NOT NULL DEFAULT ''",
            [],
        );

        // 4. Crear índices de optimización si no están presentes
        temp_conn
            .execute_batch(
                "
            CREATE INDEX IF NOT EXISTS idx_titulo ON cantos(titulo);
            CREATE INDEX IF NOT EXISTS idx_diapositivas_canto ON diapositivas(canto_id, orden);
            CREATE INDEX IF NOT EXISTS idx_favoritos_lookup ON favoritos(tipo, ref_id);
            CREATE INDEX IF NOT EXISTS idx_favoritos_ref ON favoritos(tipo, referencia);
            PRAGMA optimize;
            PRAGMA wal_checkpoint(TRUNCATE);
        ",
            )
            .map_err(|e| format!("Error al optimizar índices de cantos: {}", e))?;

        drop(temp_conn);

        // 5. Reemplazar la base de datos activa
        let cantos_path = self.user_data_dir.join("cantos.db");
        let _ = std::fs::remove_file(self.user_data_dir.join("cantos.db-wal"));
        let _ = std::fs::remove_file(self.user_data_dir.join("cantos.db-shm"));
        let _ = std::fs::remove_file(&cantos_path);

        std::fs::copy(src_path, &cantos_path)
            .map_err(|e| format!("No se pudo copiar el archivo a la carpeta de datos: {}", e))?;

        // Reabrir conexión SQLite
        let mut new_conn = Connection::open(&cantos_path).map_err(|e| {
            format!(
                "No se pudo reconectar a la nueva base de datos de cantos: {}",
                e
            )
        })?;

        new_conn
            .execute_batch(
                "
            PRAGMA journal_mode = WAL;
            PRAGMA synchronous = NORMAL;
            PRAGMA busy_timeout = 5000;
        ",
            )
            .map_err(|e| format!("Error configurando pragmas de SQLite: {}", e))?;
        memory_policy::configure_sqlite(&new_conn)
            .map_err(|error| format!("Error limitando la memoria de SQLite: {error}"))?;
        new_conn.set_prepared_statement_cache_capacity(64);

        online_backup::migrate(&mut new_conn, online_backup::Dataset::Cantos)
            .map_err(|e| format!("Error preparando respaldo de cantos: {e}"))?;
        self.cantos_db = new_conn;
        Ok(())
    }

    fn importar_biblias_db(
        &mut self,
        src_path: &std::path::Path,
    ) -> std::result::Result<(), String> {
        if !src_path.exists() {
            return Err("El archivo seleccionado no existe.".to_string());
        }

        // 1. Abrir temporalmente para verificar integridad y esquema
        let temp_conn = Connection::open_with_flags(
            src_path,
            rusqlite::OpenFlags::SQLITE_OPEN_READ_WRITE | rusqlite::OpenFlags::SQLITE_OPEN_CREATE,
        )
        .map_err(|e| {
            format!(
                "No se pudo abrir el archivo como base de datos SQLite: {}",
                e
            )
        })?;

        if !verificar_integridad_db(&temp_conn) {
            return Err(
                "La base de datos está dañada (falló la verificación de integridad SQLite)."
                    .to_string(),
            );
        }

        // 2. Verificar tablas necesarias
        let tiene_versiones: bool = temp_conn
            .query_row(
                "SELECT 1 FROM sqlite_master WHERE type='table' AND name='versiones'",
                [],
                |_| Ok(true),
            )
            .unwrap_or(false);
        if !tiene_versiones {
            return Err("El archivo no es una base de datos de biblias válida (falta la tabla 'versiones').".to_string());
        }

        let tiene_versiculos: bool = temp_conn
            .query_row(
                "SELECT 1 FROM sqlite_master WHERE type='table' AND name='versiculos'",
                [],
                |_| Ok(true),
            )
            .unwrap_or(false);
        if !tiene_versiculos {
            return Err("El archivo no es una base de datos de biblias válida (falta la tabla 'versiculos').".to_string());
        }

        let total_versiculos: i64 = temp_conn
            .query_row("SELECT COUNT(*) FROM versiculos", [], |r| r.get(0))
            .unwrap_or(0);
        if total_versiculos == 0 {
            return Err("La base de datos no contiene versículos bíblicos.".to_string());
        }

        // 3. Crear índices de optimización si no están presentes
        temp_conn.execute_batch("
            CREATE INDEX IF NOT EXISTS idx_versiculos_capitulo ON versiculos(version_id, libro_numero, capitulo, versiculo);
            CREATE INDEX IF NOT EXISTS idx_versiculos_libros ON versiculos(version_id, libro_numero);
            CREATE INDEX IF NOT EXISTS idx_versiones_id ON versiones(id);
            PRAGMA optimize;
            PRAGMA wal_checkpoint(TRUNCATE);
        ").map_err(|e| format!("Error al optimizar índices de biblias: {}", e))?;

        drop(temp_conn);

        // 4. Reemplazar la base de datos activa
        let biblias_path = self.user_data_dir.join("biblias.db");
        let _ = std::fs::remove_file(self.user_data_dir.join("biblias.db-wal"));
        let _ = std::fs::remove_file(self.user_data_dir.join("biblias.db-shm"));
        let _ = std::fs::remove_file(&biblias_path);

        std::fs::copy(src_path, &biblias_path)
            .map_err(|e| format!("No se pudo copiar el archivo a la carpeta de datos: {}", e))?;

        // Reabrir conexión SQLite
        let mut new_conn = Connection::open(&biblias_path).map_err(|e| {
            format!(
                "No se pudo reconectar a la nueva base de datos de biblias: {}",
                e
            )
        })?;

        new_conn
            .execute_batch(
                "
            PRAGMA journal_mode = WAL;
            PRAGMA synchronous = NORMAL;
            PRAGMA busy_timeout = 5000;
        ",
            )
            .map_err(|e| format!("Error configurando pragmas de SQLite: {}", e))?;
        memory_policy::configure_sqlite(&new_conn)
            .map_err(|error| format!("Error limitando la memoria de SQLite: {error}"))?;
        new_conn.set_prepared_statement_cache_capacity(64);

        online_backup::migrate(&mut new_conn, online_backup::Dataset::Biblias)
            .map_err(|e| format!("Error preparando respaldo de Biblias: {e}"))?;
        self.biblias_db = new_conn;
        self.chapter_cache.clear();
        self.versiones.clear();
        self.procesar_versiones();
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Proyector
// ---------------------------------------------------------------------------
#[cfg(not(target_os = "windows"))]
fn mover_proyector_a_pantalla(
    p_weak: slint::Weak<ProjectorWindow>,
    x: i32,
    y: i32,
    width: u32,
    height: u32,
) {
    let intentos: &[(u64, bool)] = &[(200, false), (700, true)];
    for &(delay_ms, es_ultimo) in intentos {
        let p_clone = p_weak.clone();
        thread::spawn(move || {
            thread::sleep(std::time::Duration::from_millis(delay_ms));
            let _ = slint::invoke_from_event_loop(move || {
                if let Some(p) = p_clone.upgrade() {
                    let (x, y, width, height) =
                        projector_window::monitor_bounds(p.window(), (x, y))
                            .unwrap_or((x, y, width, height));
                    // Una ventana maximizada no cambia de monitor hasta restaurarla.
                    let actual = p.window().position();
                    let en_destino = (x..x + width as i32).contains(&actual.x)
                        && (y..y + height as i32).contains(&actual.y);
                    if !en_destino {
                        p.window().set_maximized(false);
                    }
                    p.window().set_position(slint::PhysicalPosition::new(x, y));
                    p.window().set_size(slint::PhysicalSize::new(width, height));
                    if es_ultimo {
                        p.window().set_maximized(true);
                    }
                }
            });
        });
    }
}

// ---------------------------------------------------------------------------
// ── Cálculo de tamaño de fuente para la proyección ──────────────────────────
//
// NUEVO PARADIGMA (feature de "tamaño máximo sin desborde"):
//   Tanto para cantos como para versículos, el texto se dimensiona por
//   defecto al TAMAÑO MÁXIMO que cabe en el espacio disponible de la
//   segunda pantalla (llenando el mayor espacio posible, sin desbordar).
//   El "scale" (el % de tamaño en las opciones de fondo) permite REDUCIR
//   ese tamaño máximo, pero nunca superarlo — así nunca hay desborde,
//   sin importar el texto.
//   La referencia/cita bíblica NO pasa por este cálculo: tiene tamaño
//   fijo definido directamente en projector.ui.slint (36px), tal como
//   se requiere.
// ---------------------------------------------------------------------------

// Constantes que deben coincidir exactamente con los valores del .slint
const PROJ_PADDING: f32 = 30.0; // padding-* del VerticalLayout en ProjectorWindow
const REF_ZONE_H: f32 = 90.0; // height del bloque "if referencia != """
#[allow(dead_code)]
const CHAR_W: f32 = 0.48; // calibrado para font-weight 900 + Google Sans
#[allow(dead_code)]
const LINE_H: f32 = 1.10; // line-height efectivo del Text de Slint

/// Búsqueda binaria basada en MEDICIÓN REAL del motor de layout de Slint,
/// no en una fórmula matemática que estima el ancho de caracteres. Esto
/// garantiza el mismo resultado visual sin importar el sistema operativo,
/// distro, o fuente de reemplazo que termine usando el renderizador.
fn buscar_tamano_optimo(
    alto_util: f32,
    max_size: f32,
    mut medir_fn: impl FnMut(f32) -> f32,
) -> f32 {
    let mut min_size: f32 = 12.0;
    let mut max_size = max_size.max(min_size + 1.0);

    for _ in 0..14 {
        let mid = (min_size + max_size) / 2.0;
        let altura_real = medir_fn(mid);
        if altura_real <= alto_util {
            min_size = mid;
        } else {
            max_size = mid;
        }
    }

    min_size.clamp(12.0, alto_util)
}

const FONT_SIZE_MAXIMO: f32 = 130.0;

/// Vuelve a detectar los monitores. Si la detección falla conserva el último resultado.
fn actualizar_pantalla_proyeccion(
    destino: &Mutex<Option<(i32, i32, u32, u32)>>,
    roles: &Mutex<HashMap<i32, i32>>,
) {
    match pantallas::detectar() {
        Ok(lista) => {
            let elegida = pantallas::elegir_proyector(&lista, &roles.lock().unwrap());
            *destino.lock().unwrap() = elegida.map(|p| (p.x, p.y, p.width, p.height));
        }
        Err(error) => println!("No se pudieron detectar pantallas: {error}"),
    }
}

/// Área de proyección en píxeles lógicos. Con la ventana visible manda su tamaño real;
/// antes de abrirla se usa el monitor detectado y se corrige en `area_cambiada`.
fn area_proyeccion(p: &ProjectorWindow, info: Option<(i32, i32, u32, u32)>) -> (f32, f32) {
    let ventana = p.window();
    let size = ventana.size();
    if ventana.is_visible() && size.width > 0 && size.height > 0 {
        return pantallas::tamano_logico(size.width, size.height, ventana.scale_factor());
    }
    info.map_or((1920.0, 1080.0), |(_, _, w, h)| (w as f32, h as f32))
}

fn ajustar_letra_proyectada(
    ui: &AppWindow,
    p: &ProjectorWindow,
    medidor: &MedidorWindow,
    info: Option<(i32, i32, u32, u32)>,
) {
    let texto = p.get_texto_proyeccion();
    if texto.is_empty() {
        return;
    }
    let (ancho, alto) = area_proyeccion(p, info);
    let es_versiculo = !p.get_referencia().is_empty();
    let escala = if es_versiculo {
        ui.get_biblias_font_scale()
    } else {
        ui.get_cantos_font_scale()
    };
    let calcular = if es_versiculo {
        calcular_font_size_versiculo
    } else {
        calcular_font_size_canto
    };
    p.set_tamano_letra(calcular(
        medidor,
        &texto,
        ancho,
        alto,
        escala,
        ui.get_margen_izquierdo(),
        ui.get_margen_derecho(),
        ui.get_margen_superior(),
        ui.get_margen_inferior(),
        &ui.get_proyeccion_font_family(),
    ));
}

/// Tamaño de fuente para CANTOS, usando medición real vía Slint.
/// `p` es la ventana del proyector, que expone `invoke_medir_altura`
/// (la función pública que agregamos en projector_ui.slint).
fn calcular_font_size_canto(
    p: &MedidorWindow,
    texto: &str,
    screen_w: f32,
    screen_h: f32,
    scale: f32,
    m_izq: f32,
    m_der: f32,
    m_sup: f32,
    m_inf: f32,
    font_family: &str,
) -> f32 {
    p.set_text_font_family(SharedString::from(font_family));
    let ancho_util = (screen_w - PROJ_PADDING * 2.0 - m_izq - m_der).max(10.0);
    let alto_util = (screen_h - PROJ_PADDING * 2.0 - m_sup - m_inf).max(10.0);
    let techo = FONT_SIZE_MAXIMO.min(alto_util);
    let maximo = buscar_tamano_optimo(alto_util, techo, |candidato| {
        p.invoke_medir_altura(SharedString::from(texto), ancho_util, candidato)
    });
    (maximo * scale).min(maximo)
}

fn calcular_font_size_versiculo(
    p: &MedidorWindow,
    texto: &str,
    screen_w: f32,
    screen_h: f32,
    scale: f32,
    m_izq: f32,
    m_der: f32,
    m_sup: f32,
    m_inf: f32,
    font_family: &str,
) -> f32 {
    p.set_text_font_family(SharedString::from(font_family));
    let ancho_util = (screen_w - PROJ_PADDING * 2.0 - m_izq - m_der).max(10.0);
    let alto_util = (screen_h - PROJ_PADDING * 2.0 - REF_ZONE_H - 8.0 - m_sup - m_inf).max(10.0);
    let techo = FONT_SIZE_MAXIMO.min(alto_util);
    let maximo = buscar_tamano_optimo(alto_util, techo, |candidato| {
        p.invoke_medir_altura(SharedString::from(texto), ancho_util, candidato)
    });
    (maximo * scale).min(maximo)
}
// ---------------------------------------------------------------------------
// Reproductor de video nativo (GStreamer)
// ---------------------------------------------------------------------------
// Una espera infinita puede sobrevivir al flushing del bus. Acotar la espera
// permite liberar el hilo aunque el pipeline no publique más mensajes.
fn siguiente_mensaje_pipeline(
    bus: &gst::Bus,
    generacion: &std::sync::atomic::AtomicU64,
    mi_generacion: u64,
) -> Option<gst::Message> {
    while generacion.load(Ordering::Acquire) == mi_generacion {
        if let Some(msg) = bus.timed_pop(gst::ClockTime::from_mseconds(100)) {
            return Some(msg);
        }
    }
    None
}

fn preview_pixel_buffer(
    sample: &gst::Sample,
    cached: &mut Option<(gst::Caps, gst_video::VideoInfo)>,
) -> Option<SharedPixelBuffer<slint::Rgba8Pixel>> {
    let caps = sample.caps()?;
    if cached
        .as_ref()
        .is_none_or(|(previous, _)| previous.as_ref() != caps)
    {
        *cached = Some((caps.to_owned(), gst_video::VideoInfo::from_caps(caps).ok()?));
    }
    let info = &cached.as_ref()?.1;
    let map = sample.buffer()?.map_readable().ok()?;
    let stride = usize::try_from(info.stride()[0]).ok()?;
    let offset = info.offset()[0];
    let row_bytes = info.width() as usize * 4;
    let mut pixels = SharedPixelBuffer::<slint::Rgba8Pixel>::new(info.width(), info.height());
    for (row, destination) in pixels
        .make_mut_bytes()
        .chunks_exact_mut(row_bytes)
        .enumerate()
    {
        let start = offset + row * stride;
        destination.copy_from_slice(map.as_slice().get(start..start + row_bytes)?);
    }
    Some(pixels)
}

fn queue_video_frame(
    queue: &Arc<memory_policy::LatestFrame<SharedPixelBuffer<slint::Rgba8Pixel>>>,
    pixels: SharedPixelBuffer<slint::Rgba8Pixel>,
    render: impl FnOnce(SharedPixelBuffer<slint::Rgba8Pixel>) + Send + 'static,
) {
    if queue.submit(pixels) {
        let pending = Arc::clone(queue);
        if slint::invoke_from_event_loop(move || {
            if let Some(pixels) = pending.take() {
                render(pixels);
            }
        })
        .is_err()
        {
            queue.take();
        }
    }
}

struct NativeVideoPlayer {
    pipeline: Option<gst::Element>,
    bus_thread: Option<thread::JoinHandle<()>>,
    preview_capsfilter: Option<gst::Element>,
    generacion: Arc<std::sync::atomic::AtomicU64>,
    pausado_por_usuario: Arc<AtomicBool>,
}

impl NativeVideoPlayer {
    fn new() -> Self {
        Self {
            pipeline: None,
            bus_thread: None,
            preview_capsfilter: None,
            generacion: Arc::new(std::sync::atomic::AtomicU64::new(0)),
            pausado_por_usuario: Arc::new(AtomicBool::new(false)),
        }
    }

    pub fn reproducir(
        &mut self,
        ruta: &str,
        proj_weak: slint::Weak<ProjectorWindow>,
        is_loop: bool,
        es_biblioteca: bool,
    ) {
        self.detener();
        self.pausado_por_usuario.store(false, Ordering::Release);
        self.generacion.fetch_add(1, Ordering::AcqRel);
        let mi_generacion = self.generacion.load(Ordering::Acquire);
        let uri = match gst::glib::filename_to_uri(media_path::ruta_absoluta(ruta), None) {
            Ok(uri) => uri,
            Err(error) => {
                eprintln!("No se pudo abrir el video {ruta}: {error}");
                return;
            }
        };
        let pipeline = gst::ElementFactory::make("playbin")
            .property("uri", &uri)
            .build()
            .unwrap();

        // Si detectamos un decodificador acelerado por hardware disponible,
        // lo insertamos en la lista de elementos preferidos de playbin.
        // Esto NO rompe nada si el decodificador falla con un archivo en
        // particular: GStreamer sigue teniendo el decodificador de software
        // como respaldo, playbin elige el que mejor funcione para ese stream.
        if let Some(nombre_hw) = DECODIFICADOR_HW.as_deref() {
            if let Some(factory) = gst::ElementFactory::find(nombre_hw) {
                // element-factories con rank alto tienen prioridad; al marcar
                // explícitamente este factory con un rank máximo temporal,
                // le indicamos a playbin que lo prefiera sobre el de software
                // para esta sesión, sin desinstalar ni bloquear el de software.
                factory.set_rank(gst::Rank::from(<i32>::from(gst::Rank::PRIMARY) + 100));
            }
        }

        // ── Downscale ANTES del appsink...
        let videoconvert = gst::ElementFactory::make("videoconvert").build().unwrap();
        let videoscale = gst::ElementFactory::make("videoscale").build().unwrap();
        let capsfilter = gst::ElementFactory::make("capsfilter")
            .property(
                "caps",
                &gst::Caps::builder("video/x-raw")
                    .field("format", "RGBA")
                    // Rango: reduce los videos grandes sin ampliar por CPU los pequeños;
                    // la tarjeta gráfica ya los ajusta a la pantalla.
                    .field(
                        "width",
                        gst::IntRange::<i32>::new(1, resolucion_fondo_proyeccion() as i32),
                    )
                    // Sin PAR 1/1, videoscale conserva el ancho pedido y compensa
                    // con píxeles no cuadrados, que Slint dibuja aplastados.
                    .field("pixel-aspect-ratio", gst::Fraction::new(1, 1))
                    .build(),
            )
            .build()
            .unwrap();

        let appsink = gst_app::AppSink::builder()
            .enable_last_sample(false)
            .max_buffers(1)
            .drop(true)
            .build();
        appsink.set_property("sync", true);

        let sink_bin = gst::Bin::new();
        sink_bin
            .add_many([
                &videoconvert,
                &videoscale,
                &capsfilter,
                appsink.upcast_ref(),
            ])
            .unwrap();
        gst::Element::link_many([
            &videoconvert,
            &videoscale,
            &capsfilter,
            appsink.upcast_ref(),
        ])
        .unwrap();
        let pad = videoconvert.static_pad("sink").unwrap();
        let ghost_pad = gst::GhostPad::with_target(&pad).unwrap();
        sink_bin.add_pad(&ghost_pad).unwrap();

        pipeline.set_property("video-sink", &sink_bin);
        // } <--- ¡ESTA LLAVE FUE ELIMINADA PORQUE CERRABA LA FUNCIÓN ANTES DE TIEMPO!

        pipeline.set_property("volume", 1.0f64);
        pipeline.set_property("mute", false);

        // Las caps suelen ser constantes durante miles de frames; recalcular
        // VideoInfo únicamente cuando se renegocian.
        let mut cached_video_info: Option<(gst::Caps, gst_video::VideoInfo)> = None;
        let frame_queue = Arc::new(memory_policy::LatestFrame::default());
        appsink.set_callbacks(
            gst_app::AppSinkCallbacks::builder()
                .new_sample(move |appsink| {
                    let sample = match appsink.pull_sample() {
                        Ok(s) => s,
                        Err(_) => return Ok(gst::FlowSuccess::Ok),
                    };
                    let Some(pixel_buffer) = preview_pixel_buffer(&sample, &mut cached_video_info)
                    else {
                        return Ok(gst::FlowSuccess::Ok);
                    };

                    if !es_biblioteca {
                        previa::copiar_fotograma(&pixel_buffer);
                    }
                    let proj_clone = proj_weak.clone();
                    let es_bib = es_biblioteca;
                    queue_video_frame(&frame_queue, pixel_buffer, move |pixel_buffer| {
                        if let Some(p) = proj_clone.upgrade() {
                            let img = slint::Image::from_rgba8(pixel_buffer);
                            if es_bib {
                                p.set_biblioteca_video_frame(img);
                            } else {
                                p.set_fondo_video_frame(img);
                            }
                        }
                    });
                    Ok(gst::FlowSuccess::Ok)
                })
                .build(),
        );
        // <--- LLAVE AÑADIDA AQUÍ PARA CERRAR LA FUNCIÓN CORRECTAMENTE
        if let Err(e) = pipeline.set_state(gst::State::Playing) {
            eprintln!("Error al iniciar el pipeline de video: {:?}", e);
            let _ = pipeline.set_state(gst::State::Null);
            return; // no reproduce, pero no tumba el programa
        }
        self.pipeline = Some(pipeline.clone());
        let bus = pipeline.bus().unwrap();
        let pipeline_clone = pipeline.clone();
        let generacion_hilo = Arc::clone(&self.generacion);
        let pausado_hilo = Arc::clone(&self.pausado_por_usuario);
        self.bus_thread = Some(thread::spawn(move || {
            while let Some(msg) = siguiente_mensaje_pipeline(&bus, &generacion_hilo, mi_generacion)
            {
                // Si esta generación ya no es la vigente (se llamó a
                // detener() o reproducir() de nuevo mientras tanto),
                // este hilo pertenece a un pipeline "fantasma": lo
                // ignoramos por completo para no pisar el estado del
                // pipeline actual (esto arregla que un video se
                // detuviera solo, o que reviviera tras pausarlo).
                if generacion_hilo.load(Ordering::Acquire) != mi_generacion {
                    break;
                }
                match msg.view() {
                    gst::MessageView::Eos(..) => {
                        if generacion_hilo.load(Ordering::Acquire) != mi_generacion {
                            break;
                        }
                        if is_loop && !pausado_hilo.load(Ordering::Acquire) {
                            let _ = pipeline_clone.seek_simple(
                                gst::SeekFlags::FLUSH | gst::SeekFlags::KEY_UNIT,
                                gst::ClockTime::ZERO,
                            );
                            let _ = pipeline_clone.set_state(gst::State::Playing);
                        } else {
                            let _ = pipeline_clone.set_state(gst::State::Paused);
                        }
                    }
                    gst::MessageView::Error(err) => {
                        println!("Error de reproducción: {}", err.error());
                        break;
                    }
                    _ => {}
                }
            }
        }));
    }

    fn detener(&mut self) {
        // Invalida cualquier hilo de bus que siga vivo de una reproducción
        // anterior, para que no reaccione a mensajes tardíos del pipeline
        // viejo (causa raíz de los 3 bugs reportados).
        self.generacion.fetch_add(1, Ordering::AcqRel);
        self.preview_capsfilter = None;
        let pipeline = self.pipeline.take();
        if let Some(pipeline) = &pipeline {
            // Despierta el consumidor sin esperar al siguiente timeout.
            if let Some(bus) = pipeline.bus() {
                let _ = bus.post(
                    gst::message::Application::builder(
                        gst::Structure::builder("readyshow-stop").build(),
                    )
                    .build(),
                );
            }
        }
        if let Some(bus_thread) = self.bus_thread.take() {
            let _ = bus_thread.join();
        }
        // Ningún manejador de EOS puede reactivar el pipeline después de Null.
        if let Some(pipeline) = pipeline {
            if let Some(bus) = pipeline.bus() {
                bus.set_flushing(true);
            }
            let _ = pipeline.set_state(gst::State::Null);
        }
    }

    pub fn reproducir_preview(&mut self, ruta: &str, ui_weak: slint::Weak<AppWindow>, height: u32) {
        self.detener();
        let uri = match gst::glib::filename_to_uri(media_path::ruta_absoluta(ruta), None) {
            Ok(uri) => uri,
            Err(error) => {
                eprintln!("No se pudo abrir el video {ruta}: {error}");
                return;
            }
        };
        let pipeline = gst::ElementFactory::make("playbin")
            .property("uri", &uri)
            .build()
            .unwrap();
        pipeline.set_property("volume", 0.0f64);

        if let Some(nombre_hw) = DECODIFICADOR_HW.as_deref() {
            if let Some(factory) = gst::ElementFactory::find(nombre_hw) {
                factory.set_rank(gst::Rank::from(<i32>::from(gst::Rank::PRIMARY) + 100));
            }
        }
        // La calidad seleccionada solo limita los frames de la vista previa.
        let videoconvert = gst::ElementFactory::make("videoconvert").build().unwrap();
        let videoscale = gst::ElementFactory::make("videoscale").build().unwrap();
        let capsfilter = gst::ElementFactory::make("capsfilter")
            .property("caps", preview_resolution::video_caps(height))
            .build()
            .unwrap();

        let appsink = gst_app::AppSink::builder()
            .enable_last_sample(false)
            .max_buffers(1)
            .drop(true)
            .build();
        appsink.set_property("sync", true);

        let sink_bin = gst::Bin::new();
        sink_bin
            .add_many([
                &videoconvert,
                &videoscale,
                &capsfilter,
                appsink.upcast_ref(),
            ])
            .unwrap();
        gst::Element::link_many([
            &videoconvert,
            &videoscale,
            &capsfilter,
            appsink.upcast_ref(),
        ])
        .unwrap();
        let pad = videoconvert.static_pad("sink").unwrap();
        let ghost_pad = gst::GhostPad::with_target(&pad).unwrap();
        sink_bin.add_pad(&ghost_pad).unwrap();

        pipeline.set_property("video-sink", &sink_bin);

        self.preview_capsfilter = Some(capsfilter.clone());
        let ui_weak_appsink = ui_weak.clone();
        let ui_weak_preroll = ui_weak.clone();
        // Las caps suelen ser constantes durante miles de frames; recalcular
        // VideoInfo únicamente cuando se renegocian.
        let mut cached_video_info: Option<(gst::Caps, gst_video::VideoInfo)> = None;
        let frame_queue = Arc::new(memory_policy::LatestFrame::default());
        let preroll_queue = Arc::clone(&frame_queue);
        appsink.set_callbacks(
            gst_app::AppSinkCallbacks::builder()
                .new_sample(move |appsink| {
                    let sample = match appsink.pull_sample() {
                        Ok(s) => s,
                        Err(_) => return Ok(gst::FlowSuccess::Ok),
                    };
                    let Some(pixel_buffer) = preview_pixel_buffer(&sample, &mut cached_video_info)
                    else {
                        return Ok(gst::FlowSuccess::Ok);
                    };
                    let ui_clone = ui_weak_appsink.clone();
                    queue_video_frame(&frame_queue, pixel_buffer, move |pixel_buffer| {
                        if let Some(ui) = ui_clone.upgrade() {
                            ui.set_preview_video_frame(slint::Image::from_rgba8(pixel_buffer));
                        }
                    });
                    Ok(gst::FlowSuccess::Ok)
                })
                .new_preroll(move |appsink| {
                    if let Ok(sample) = appsink.pull_preroll() {
                        if let Some(pixel_buffer) = preview_pixel_buffer(&sample, &mut None) {
                            let weak = ui_weak_preroll.clone();
                            queue_video_frame(&preroll_queue, pixel_buffer, move |pixel_buffer| {
                                if let Some(ui) = weak.upgrade() {
                                    ui.set_preview_video_frame(slint::Image::from_rgba8(
                                        pixel_buffer,
                                    ));
                                }
                            });
                        }
                    }
                    Ok(gst::FlowSuccess::Ok)
                })
                .build(),
        );

        let bus = pipeline.bus().unwrap();
        let pipeline_clone = pipeline.clone();
        let mi_generacion = self.generacion.load(Ordering::Acquire);
        let generacion_hilo = Arc::clone(&self.generacion);
        let pausado_hilo = Arc::clone(&self.pausado_por_usuario);
        let ui_weak_bus = ui_weak.clone();
        self.pipeline = Some(pipeline.clone());
        self.bus_thread = Some(thread::spawn(move || {
            while let Some(msg) = siguiente_mensaje_pipeline(&bus, &generacion_hilo, mi_generacion)
            {
                if generacion_hilo.load(Ordering::Acquire) != mi_generacion {
                    break;
                }
                match msg.view() {
                    gst::MessageView::Eos(..) => {
                        if generacion_hilo.load(Ordering::Acquire) != mi_generacion {
                            break;
                        }
                        let _ = pipeline_clone.seek_simple(
                            gst::SeekFlags::FLUSH | gst::SeekFlags::KEY_UNIT,
                            gst::ClockTime::ZERO,
                        );
                        let _ = pipeline_clone.set_state(gst::State::Paused);
                        pausado_hilo.store(true, Ordering::Release);
                        let ui_weak_bus = ui_weak_bus.clone();
                        let _ = slint::invoke_from_event_loop(move || {
                            if let Some(ui) = ui_weak_bus.upgrade() {
                                ui.set_is_preview_playing(false);
                            }
                        });
                    }
                    gst::MessageView::Error(err) => {
                        println!("Error de reproducción preview: {}", err.error());
                        break;
                    }
                    _ => {}
                }
            }
        }));

        if let Err(e) = pipeline.set_state(gst::State::Playing) {
            eprintln!("Error al iniciar el pipeline de video: {:?}", e);
            self.detener();
            return;
        }
        self.pipeline = Some(pipeline);
    }

    pub fn set_preview_resolution(&self, height: u32) {
        if let Some(filter) = &self.preview_capsfilter {
            filter.set_property("caps", preview_resolution::video_caps(height));
            // Un seek al mismo punto renegocia también el frame de un video pausado.
            if let Some(pipeline) = &self.pipeline {
                if let Some(position) = pipeline.query_position::<gst::ClockTime>() {
                    let _ = pipeline
                        .seek_simple(gst::SeekFlags::FLUSH | gst::SeekFlags::ACCURATE, position);
                }
            }
        }
    }

    pub fn toggle_play_pause(&mut self) -> bool {
        if let Some(pipeline) = &self.pipeline {
            let (_, state, _) = pipeline.state(gst::ClockTime::NONE);
            if state == gst::State::Playing {
                pipeline.set_state(gst::State::Paused).unwrap();
                self.pausado_por_usuario.store(true, Ordering::Release);
                return false;
            } else {
                pipeline.set_state(gst::State::Playing).unwrap();
                self.pausado_por_usuario.store(false, Ordering::Release);
                return true;
            }
        }
        false
    }

    pub fn get_position_and_duration(&self) -> (u64, u64) {
        if let Some(pipeline) = &self.pipeline {
            let pos = pipeline
                .query_position::<gst::ClockTime>()
                .map_or(0, |t| t.mseconds());
            let dur = pipeline
                .query_duration::<gst::ClockTime>()
                .map_or(0, |t| t.mseconds());
            return (pos, dur);
        }
        (0, 0)
    }

    pub fn seek_percentage(&self, percent: f32) {
        if let Some(pipeline) = &self.pipeline {
            let dur = pipeline
                .query_duration::<gst::ClockTime>()
                .map_or(0, |t| t.nseconds());
            if dur > 0 {
                let target_ns = (dur as f64 * percent as f64) as u64;
                let _ = pipeline.seek_simple(
                    gst::SeekFlags::FLUSH | gst::SeekFlags::ACCURATE,
                    gst::ClockTime::from_nseconds(target_ns),
                );
            }
        }
    }

    pub fn seek_relativo(&self, delta_secs: f64) {
        if let Some(pipeline) = &self.pipeline {
            let dur = pipeline
                .query_duration::<gst::ClockTime>()
                .map_or(0, |t| t.nseconds());
            let pos = pipeline
                .query_position::<gst::ClockTime>()
                .map_or(0, |t| t.nseconds());
            let delta_ns = (delta_secs * 1_000_000_000.0) as i64;
            let target_ns = if delta_ns < 0 {
                pos.saturating_sub((-delta_ns) as u64)
            } else if dur > 0 {
                (pos + delta_ns as u64).min(dur)
            } else {
                pos + delta_ns as u64
            };
            let _ = pipeline.seek_simple(
                gst::SeekFlags::FLUSH | gst::SeekFlags::ACCURATE,
                gst::ClockTime::from_nseconds(target_ns),
            );
        }
    }

    pub fn set_mute(&self, mute: bool) {
        if let Some(pipeline) = &self.pipeline {
            pipeline.set_property("mute", mute);
        }
    }
}

impl Drop for NativeVideoPlayer {
    fn drop(&mut self) {
        self.detener();
    }
}

// ---------------------------------------------------------------------------
// Estilos del proyector
// ---------------------------------------------------------------------------

fn limpiar_texto_proyeccion(p: &ProjectorWindow) {
    p.set_texto_proyeccion(SharedString::from(""));
    p.set_referencia(SharedString::from(""));
}

fn aplicar_estilos(
    ui: &AppWindow,
    p: &ProjectorWindow,
    vp: &Arc<Mutex<NativeVideoPlayer>>,
    modo: &str,
    forzar_reinicio_video: bool,
) {
    let is_biblia = modo == "biblias";
    let bg_type = if is_biblia {
        ui.get_biblias_bg_type()
    } else {
        ui.get_cantos_bg_type()
    };
    let font_color = if is_biblia {
        ui.get_biblias_font_color()
    } else {
        ui.get_cantos_font_color()
    };
    let es_medio = bg_type == "imagen" || bg_type == "video";
    let opacity = if es_medio {
        if is_biblia {
            ui.get_biblias_fondo_opacity()
        } else {
            ui.get_cantos_fondo_opacity()
        }
    } else {
        0.0
    };
    p.set_text_color(font_color);
    p.set_fondo_opacity(opacity);
    //p.set_text_font_family(ui.get_proyeccion_font_family());

    if bg_type == "negro" {
        vp.lock().unwrap().detener();
        p.set_es_video(false);
        p.set_bg_color(slint::Color::from_rgb_u8(0, 0, 0));
        p.set_mostrar_imagen(false);
    } else if bg_type == "blanco" {
        vp.lock().unwrap().detener();
        p.set_es_video(false);
        p.set_bg_color(slint::Color::from_rgb_u8(255, 255, 255));
        p.set_mostrar_imagen(false);
    } else if bg_type == "imagen" {
        vp.lock().unwrap().detener();
        p.set_es_video(false);
        p.set_bg_color(slint::Color::from_rgb_u8(0, 0, 0));
        p.set_fondo_imagen_aspecto(SharedString::from("rellenar"));
        if is_biblia && ui.get_biblias_has_image() {
            p.set_fondo_imagen(ui.get_biblias_bg_image());
            p.set_mostrar_imagen(true);
        } else if !is_biblia && ui.get_cantos_has_image() {
            p.set_fondo_imagen(ui.get_cantos_bg_image());
            p.set_mostrar_imagen(true);
        } else {
            p.set_mostrar_imagen(false);
        }
    } else if bg_type == "video" {
        p.set_bg_color(slint::Color::from_rgb_u8(0, 0, 0));
        p.set_mostrar_imagen(false);
        p.set_es_video(true);
        if forzar_reinicio_video {
            let ruta = if is_biblia {
                ui.get_biblias_video_path()
            } else {
                ui.get_cantos_video_path()
            };
            if !ruta.is_empty() {
                vp.lock()
                    .unwrap()
                    .reproducir(ruta.as_str(), p.as_weak(), true, false);
            } else {
                vp.lock().unwrap().detener();
            }
        }
    }
}

fn actualizar_overlay_estilos(
    ui: &AppWindow,
    state: &Arc<Mutex<AppState>>,
    overlay: &Arc<Mutex<EstadoOverlay>>,
    modo: &str,
    solo_texto: bool,
) {
    let is_biblia = modo == "biblias";
    let bg_type = if is_biblia {
        ui.get_biblias_bg_type()
    } else {
        ui.get_cantos_bg_type()
    };
    let font_color = if is_biblia {
        ui.get_biblias_font_color()
    } else {
        ui.get_cantos_font_color()
    };
    let opacity = if is_biblia {
        ui.get_biblias_fondo_opacity()
    } else {
        ui.get_cantos_fondo_opacity()
    };

    let mut e = overlay.lock().unwrap();

    if solo_texto {
        e.fondo_tipo = "transparente".to_string();
        e.fondo_color.clear();
        e.fondo_opacity = 0.0;
        e.fondo_ajuste = "cover".to_string();
        e.fondo_imagen_bytes = Default::default();
        e.color_texto = color_a_hex(font_color);
        e.fondo_version += 1;
        return;
    }

    if bg_type == "video" {
        let ruta = if is_biblia {
            ui.get_biblias_video_path()
        } else {
            ui.get_cantos_video_path()
        };
        e.color_texto = color_a_hex(font_color);
        e.fondo_imagen_bytes = Default::default();
        e.fondo_opacity = opacity;
        e.fondo_ajuste = "cover".to_string();
        if std::path::Path::new(ruta.as_str()).is_file() {
            if e.fondo_video_ruta != ruta.as_str() {
                e.fondo_video_ruta = ruta.to_string();
                e.fondo_video_token += 1;
            }
            e.fondo_tipo = "video".to_string();
        } else {
            e.fondo_tipo = "color".to_string();
            e.fondo_color = "#000000".to_string();
        }
        e.fondo_version += 1;
        return;
    }

    if bg_type == "imagen" {
        let idx = if is_biblia {
            ui.get_biblias_selected_img()
        } else {
            ui.get_cantos_selected_img()
        };
        let ruta = {
            let st = state.lock().unwrap();
            let paths = if is_biblia {
                &st.biblias_image_paths
            } else {
                &st.cantos_image_paths
            };
            if idx >= 0 {
                paths.get(idx as usize).cloned()
            } else {
                None
            }
        };
        if let Some(ruta) = ruta {
            if e.usar_imagen(&ruta, content_type_desde_extension(&ruta)) {
                e.fondo_tipo = "imagen".to_string();
                e.fondo_opacity = opacity;
                e.fondo_ajuste = "cover".to_string();
                e.color_texto = color_a_hex(font_color);
                return;
            }
        }
        // Ruta inválida/borrada: cae a negro para no dejar el overlay roto.
        e.fondo_tipo = "color".to_string();
        e.fondo_color = "#000000".to_string();
        e.color_texto = color_a_hex(font_color);
        e.fondo_imagen_bytes = Default::default();
        e.fondo_version += 1;
        return;
    }

    // "negro" o "blanco"
    e.fondo_tipo = "color".to_string();
    e.fondo_color = if bg_type == "blanco" {
        "#ffffff".to_string()
    } else {
        "#000000".to_string()
    };
    e.color_texto = color_a_hex(font_color);
    e.fondo_opacity = 0.0;
    e.fondo_ajuste = "cover".to_string();
    e.fondo_imagen_bytes = Default::default();
    e.fondo_version += 1;
}

// ---------------------------------------------------------------------------
// Estructuras auxiliares para multimedia/PDF
// ---------------------------------------------------------------------------
struct MediaData {
    path: String,
    name: String,
    aspecto: String,
    is_loop: bool,
}
struct PdfData {
    name: String,
    thumb_path: String,
    pages: Vec<String>,
    /// Última página proyectada.
    ultima: Option<usize>,
}

// ---------------------------------------------------------------------------
// Soporte PPTX/ODP vía LibreOffice
// ---------------------------------------------------------------------------

/// Encuentra el ejecutable de LibreOffice instalado en el sistema.
fn encontrar_soffice() -> Option<PathBuf> {
    if cfg!(target_os = "windows") {
        let candidatos = [
            r"C:\Program Files\LibreOffice\program\soffice.exe",
            r"C:\Program Files (x86)\LibreOffice\program\soffice.exe",
        ];
        candidatos.iter().map(PathBuf::from).find(|p| p.exists())
    } else {
        // Linux/Mac: verifica que "soffice" exista en el PATH antes de
        // devolverlo, para no dar un falso positivo.
        std::process::Command::new("which")
            .arg("soffice")
            .output()
            .ok()
            .filter(|o| o.status.success())
            .map(|_| PathBuf::from("soffice"))
    }
}

/// true si LibreOffice ya está disponible en el sistema (sin instalar nada).
fn libreoffice_disponible() -> bool {
    encontrar_soffice().is_some()
}

/// Convierte un .pptx/.ppt/.odp a PDF usando LibreOffice en modo headless.
/// Devuelve la ruta del PDF generado, o None si falla.
fn convertir_pptx_a_pdf(
    input: &std::path::Path,
    user_data_dir: &std::path::Path,
) -> Option<PathBuf> {
    let out_dir = user_data_dir.join("tmp_conversion");
    std::fs::create_dir_all(&out_dir).ok()?;

    let soffice_bin = encontrar_soffice()?;

    let status = std::process::Command::new(soffice_bin)
        .args([
            "--headless",
            "--norestore",
            "--convert-to",
            "pdf",
            "--outdir",
        ])
        .arg(&out_dir)
        .arg(input)
        .status()
        .ok()?;

    if !status.success() {
        return None;
    }

    let stem = input.file_stem()?.to_string_lossy().to_string();
    let generado = out_dir.join(format!("{}.pdf", stem));
    if generado.exists() {
        Some(generado)
    } else {
        None
    }
}

/// Punto de entrada único de instalación: decide según el sistema operativo.
fn instalar_libreoffice(ui_weak: &slint::Weak<AppWindow>) -> bool {
    if cfg!(target_os = "windows") {
        instalar_libreoffice_windows(ui_weak)
    } else {
        instalar_libreoffice_linux(ui_weak)
    }
}

/// WINDOWS: descarga el .msi oficial vigente, lo verifica y lo instala.
/// Dispara UAC una vez (normal, como instalar cualquier programa).
fn instalar_libreoffice_windows(ui_weak: &slint::Weak<AppWindow>) -> bool {
    let resultado = libreoffice::instalar(|progreso| {
        let ui_t = ui_weak.clone();
        let _ = slint::invoke_from_event_loop(move || {
            if let Some(ui) = ui_t.upgrade() {
                ui.set_libreoffice_progreso(progreso);
            }
        });
    });
    if let Err(error) = resultado {
        eprintln!("No se pudo instalar LibreOffice: {error}");
        return false;
    }
    libreoffice_disponible()
}

/// LINUX: instala libreoffice-impress con el gestor de paquetes de la distro.
/// Usa `pkexec` (diálogo gráfico de contraseña), sin necesidad de terminal.
fn instalar_libreoffice_linux(_ui_weak: &slint::Weak<AppWindow>) -> bool {
    println!("🔧 Iniciando instalación de LibreOffice en Linux...");

    let gestores: &[(&str, &[&str])] = &[
        ("apt-get", &["install", "-y", "libreoffice-impress"]),
        ("dnf", &["install", "-y", "libreoffice-impress"]),
        ("pacman", &["-S", "--noconfirm", "libreoffice-impress"]),
        ("zypper", &["install", "-y", "libreoffice-impress"]),
    ];

    for (bin, args) in gestores {
        let existe = std::process::Command::new("which")
            .arg(bin)
            .output()
            .map(|o| o.status.success())
            .unwrap_or(false);
        println!("  ¿Existe {}? {}", bin, existe);
        if !existe {
            continue;
        }

        println!("  ▶ Ejecutando: pkexec {} {:?}", bin, args);
        let mut cmd_args = vec![*bin];
        cmd_args.extend_from_slice(args);
        let status = std::process::Command::new("pkexec")
            .args(&cmd_args)
            .status();

        println!("  Resultado de pkexec: {:?}", status);
        let ok = matches!(status, Ok(s) if s.success());
        let encontrado = encontrar_soffice().is_some();
        println!(
            "  ¿Instalación exitosa? {} | ¿soffice encontrado después? {}",
            ok, encontrado
        );
        return ok && encontrado;
    }

    eprintln!("No se encontró un gestor de paquetes compatible (apt-get, dnf, pacman, zypper).");
    false
}

// ---------------------------------------------------------------------------
// main()
// ---------------------------------------------------------------------------
fn main() -> Result<(), Box<dyn std::error::Error>> {
    #[cfg(windows)]
    {
        let previous_hook = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            windows_runtime::report_error(&info.to_string());
            previous_hook(info);
        }));
        let result = windows_runtime::initialize().and_then(|()| run_app());
        if let Err(error) = &result {
            windows_runtime::report_error(&error.to_string());
        }
        result
    }
    #[cfg(not(windows))]
    run_app()
}

fn run_app() -> Result<(), Box<dyn std::error::Error>> {
    // Preparar y migrar los datos antes de crear cualquier ventana Slint.
    let app_state = AppState::new()?;

    projector_window::initialize_backend()?;

    // --- 1. CREAR EL SPLASH SCREEN ---
    let splash = SplashWindow::new()?;
    // Asocia las ventanas con ReadyShow.desktop en X11 y Wayland.
    slint::set_xdg_app_id("ReadyShow")?;
    splash.set_app_version(env!("CARGO_PKG_VERSION").into());
    let splash_handle = splash.as_weak();
    splash.window().set_position(slint::LogicalPosition::new(
        (1366.0 - 500.0) / 2.0,
        (768.0 - 300.0) / 2.0,
    ));
    splash.window().show()?;
    let splash_handle_clon = splash_handle.clone();

    // --- 2. HILO SECUNDARIO PARA CARGA PESADA (SQLite + GStreamer) ---
    std::thread::spawn(move || {
        gst::init().expect("Error al inicializar GStreamer.");

        let nucleos_totales = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(2);
        let hilos_rayon = nucleos_totales.saturating_sub(1).clamp(1, 4);
        let _ = rayon::ThreadPoolBuilder::new()
            .num_threads(hilos_rayon)
            .build_global();

        // El backend ya selecciona X11/XWayland. Conservar WAYLAND_DISPLAY permite
        // que el portapapeles siga comunicándose con las aplicaciones Wayland.

        let _ = &*LIBROS_NORMALIZADOS;
        let _ = &*RE_BUSQUEDA;
        let _ = &*RE_FAV;
        let _ = &*DECODIFICADOR_HW;

        // --- 3. CONSTRUIR LA UI PRINCIPAL DENTRO DEL HILO DE EVENTOS ---
        let _ = slint::invoke_from_event_loop(move || {
            let current_biblia_libro = Arc::new(Mutex::new(-1i32));
            let current_biblia_capitulo = Arc::new(Mutex::new(-1i32));
            let segunda_pantalla: Arc<Mutex<Option<(i32, i32, u32, u32)>>> =
                Arc::new(Mutex::new(None));

            let state = Arc::new(Mutex::new(app_state));
            let ui = AppWindow::new().unwrap();
            let clipboard = Rc::new(RefCell::new(None::<arboard::Clipboard>));
            let paste_ui = ui.as_weak();
            ui.on_pegar_texto_canto(move |text, anchor, cursor, single_line| {
                let result = (|| {
                    let mut clipboard = clipboard.borrow_mut();
                    if clipboard.is_none() {
                        *clipboard = Some(arboard::Clipboard::new()?);
                    }
                    clipboard.as_mut().unwrap().get_text()
                })();
                match result {
                    Ok(pasted) => {
                        let (texto, cursor) = text_clipboard::insert(
                            text.as_str(),
                            anchor,
                            cursor,
                            &pasted,
                            single_line,
                        );
                        ResultadoPegado {
                            texto: texto.into(),
                            cursor,
                            correcto: true,
                        }
                    }
                    Err(error) => {
                        eprintln!("No se pudo pegar el texto del portapapeles: {error}");
                        mostrar_aviso(&paste_ui, "No se pudo leer texto del portapapeles");
                        ResultadoPegado {
                            texto: text,
                            cursor,
                            correcto: false,
                        }
                    }
                }
            });
            {
                let dir = state.lock().unwrap().user_data_dir.clone();
                let ui_weak = ui.as_weak();
                let sync_state = Arc::clone(&state);
                let commands = online_backup::start(dir, move |status| {
                    // Refresh expensive database models outside Slint's event loop.
                    let models = if status.restored {
                        let mut st = sync_state.lock().unwrap();
                        st.chapter_cache.clear();
                        st.versiones.clear();
                        st.procesar_versiones();
                        let favorites = st.get_favoritos_ids_cantos();
                        let songs: Vec<Canto> = st
                            .get_all_cantos()
                            .into_iter()
                            .map(|c| Canto {
                                id: c.id,
                                titulo: c.titulo.into(),
                                letra: "".into(),
                                favorito: favorites.contains(&c.id),
                            })
                            .collect();
                        let versions: Vec<SharedString> = st
                            .versiones
                            .iter()
                            .map(|v| v.nombre_completo.as_str().into())
                            .collect();
                        let first = versions.first().cloned().unwrap_or_default();
                        let books: Vec<BookInfo> = st
                            .get_libros_biblia()
                            .into_iter()
                            .map(|b| BookInfo {
                                id: b.id,
                                nombre: b.nombre.into(),
                                capitulos: b.capitulos,
                            })
                            .collect();
                        Some((songs, st.get_all_favoritos(), versions, first, books))
                    } else {
                        None
                    };
                    let weak = ui_weak.clone();
                    let _ = slint::invoke_from_event_loop(move || {
                        if let Some(ui) = weak.upgrade() {
                            ui.set_respaldo_estado(status.text.into());
                            ui.set_respaldo_ocupado(status.busy);
                            ui.set_respaldo_conectado(status.connected);
                            if let Some((songs, favorites, versions, first, books)) = models {
                                ui.set_cantos(ModelRc::from(Rc::new(VecModel::from(songs))));
                                actualizar_favoritos(&ui, favorites);
                                ui.set_bible_versions(ModelRc::from(Rc::new(VecModel::from(versions))));
                                ui.set_current_bible_version(first);
                                ui.set_bible_books(ModelRc::from(Rc::new(VecModel::from(books))));
                            }
                        }
                    });
                });
                let login_commands = commands.clone();
                let weak = ui.as_weak();
                ui.on_respaldo_iniciar_sesion(move || {
                    if login_commands
                        .try_send(online_backup::Command::Login)
                        .is_err()
                    {
                        if let Some(ui) = weak.upgrade() {
                            ui.set_respaldo_ocupado(false);
                            ui.set_respaldo_estado("No se pudo iniciar el respaldo".into());
                        }
                    }
                });
                let weak = ui.as_weak();
                ui.on_respaldo_restaurar(move || {
                    if commands.try_send(online_backup::Command::Restore).is_err() {
                        if let Some(ui) = weak.upgrade() {
                            ui.set_respaldo_ocupado(false);
                            ui.set_respaldo_estado("No se pudo iniciar la restauración".into());
                        }
                    }
                });
            }
            let proyector = projector_window::create().unwrap();
            let medidor_win = MedidorWindow::new().unwrap();
            let video_player = Arc::new(Mutex::new(NativeVideoPlayer::new()));
            let biblioteca_video_player = Arc::new(Mutex::new(NativeVideoPlayer::new()));

            let multimedia_state = Arc::new(RwLock::new(Vec::<MediaData>::new()));
            let video_state = Arc::new(RwLock::new(Vec::<MediaData>::new()));
            let pdf_state = Arc::new(RwLock::new(Vec::<PdfData>::new()));
            let preview_player = Arc::new(Mutex::new(NativeVideoPlayer::new()));

            // OPT-7: Caché de imágenes compartido entre closures que acceden a disco
            let image_cache = Arc::new(Mutex::new(memory_policy::ImageCache::new(
                96,
                memory_policy::THUMBNAIL_CACHE_BYTES,
            )));

            let image_cache_fondo = Arc::new(Mutex::new(memory_policy::ImageCache::new(
                4,
                memory_policy::BACKGROUND_CACHE_BYTES,
            )));

            let (thumb_tx, thumb_rx) = std::sync::mpsc::channel::<(String, u32, u32, Vec<u8>)>();

            // OPT-3: AtomicBool — lecturas/escrituras sin lock del SO
            let bloqueo_estilos = Arc::new(AtomicBool::new(false));
            let modo_en_vivo: Arc<Mutex<String>> = Arc::new(Mutex::new(String::new()));

            let proyector_abierto = Arc::new(AtomicBool::new(false));

            // Roles de pantallas: id_pantalla -> rol (0=sin asignar, 1=operador, 2=proyector, 3=stage)
            let _roles_pantallas: Arc<Mutex<HashMap<i32, i32>>> =
                Arc::new(Mutex::new(HashMap::new()));

            // Estado compartido para la salida por IP (overlay para OBS)

            let overlay_estado: Arc<Mutex<EstadoOverlay>> =
                Arc::new(Mutex::new(EstadoOverlay::default()));

            // Ventanas de identificación activas + su temporizador de auto-cierre.
            // Rc<RefCell<>> porque las ventanas de Slint no son Send (no pueden
            // cruzar hilos), así que todo esto vive y se maneja en el hilo principal.
            let identificar_windows: Rc<RefCell<Vec<IdentifyWindow>>> =
                Rc::new(RefCell::new(Vec::new()));
            let identificar_timer: Rc<RefCell<Option<slint::Timer>>> = Rc::new(RefCell::new(None));

            // Guarda id_pantalla -> rol asignado (0=sin asignar,1=operador,2=proyector,3=stage)
            let roles_pantallas: Arc<Mutex<HashMap<i32, i32>>> =
                Arc::new(Mutex::new(HashMap::new()));

            // ── Márgenes del proyector ───────────────────────────────────────────────
            // {
            //     let p_weak = proyector.as_weak();

            //     ui.on_actualizar_margenes(move |izq, der, sup, inf| {
            //         if let Some(p) = p_weak.upgrade() {
            //             p.set_margen_izquierdo(izq);
            //             p.set_margen_derecho(der);
            //             p.set_margen_superior(sup);
            //             p.set_margen_inferior(inf);
            //         }
            //         bsc_margenes();
            //     });
            // }

            // ── Cargar configuración persistente ────────────────────────────────────
            let user_data_dir_cfg = state.lock().unwrap().user_data_dir.clone();
            let cfg = cargar_config(&user_data_dir_cfg);

            // Restaurar rutas de galería en AppState
            {
                let mut st = state.lock().unwrap();
                st.biblias_image_paths = cfg.biblias_image_paths.clone();
                st.cantos_image_paths = cfg.cantos_image_paths.clone();
                st.biblias_video_paths = cfg.biblias_video_paths.clone();
                st.cantos_video_paths = cfg.cantos_video_paths.clone();
            }

            // Restaurar roles de pantallas guardados
            {
                let mut roles = roles_pantallas.lock().unwrap();
                for (id, rol) in &cfg.pantallas_roles {
                    roles.insert(*id, *rol);
                }
            }
            actualizar_pantalla_proyeccion(&segunda_pantalla, &roles_pantallas);

            // Restaurar multimedia proyectable
            {
                let mut mm = multimedia_state.write().unwrap();
                for i in 0..cfg.multimedia_paths.len() {
                    mm.push(MediaData {
                        path: cfg.multimedia_paths.get(i).cloned().unwrap_or_default(),
                        name: cfg.multimedia_names.get(i).cloned().unwrap_or_default(),
                        aspecto: cfg
                            .multimedia_aspectos
                            .get(i)
                            .cloned()
                            .unwrap_or_else(|| "centro".to_string()),
                        is_loop: false,
                    });
                }
            }
            {
                let mut vs = video_state.write().unwrap();
                for i in 0..cfg.video_paths.len() {
                    vs.push(MediaData {
                        path: cfg.video_paths.get(i).cloned().unwrap_or_default(),
                        name: cfg.video_names.get(i).cloned().unwrap_or_default(),
                        aspecto: "rellenar".to_string(),
                        is_loop: *cfg.video_loops.get(i).unwrap_or(&false),
                    });
                }
            }

            // Restaurar UI: apariencia
            ui.set_biblias_bg_type(SharedString::from(&cfg.biblias_bg_type));
            ui.set_cantos_bg_type(SharedString::from(&cfg.cantos_bg_type));
            ui.set_biblias_font_color(slint::Color::from_rgb_u8(
                cfg.biblias_font_color[0],
                cfg.biblias_font_color[1],
                cfg.biblias_font_color[2],
            ));
            ui.set_cantos_font_color(slint::Color::from_rgb_u8(
                cfg.cantos_font_color[0],
                cfg.cantos_font_color[1],
                cfg.cantos_font_color[2],
            ));
            ui.set_biblias_fondo_opacity(cfg.biblias_fondo_opacity);
            ui.set_cantos_fondo_opacity(cfg.cantos_fondo_opacity);
            ui.set_biblias_font_scale(if cfg.biblias_font_scale == 0.0 {
                1.0
            } else {
                cfg.biblias_font_scale
            });
            ui.set_cantos_font_scale(if cfg.cantos_font_scale == 0.0 {
                1.0
            } else {
                cfg.cantos_font_scale
            });
            let fuente_inicial = if cfg.proyeccion_font_family.is_empty() {
                "Google Sans".to_string()
            } else {
                cfg.proyeccion_font_family.clone()
            };
            ui.set_proyeccion_font_family(SharedString::from(&fuente_inicial));
            proyector.set_text_font_family(SharedString::from(&fuente_inicial));
            medidor_win.set_text_font_family(SharedString::from(&fuente_inicial));
            ui.set_margen_izquierdo(cfg.margen_izquierdo);
            ui.set_margen_derecho(cfg.margen_derecho);
            ui.set_margen_superior(cfg.margen_superior);
            ui.set_margen_inferior(cfg.margen_inferior);

            proyector.set_margen_izquierdo(cfg.margen_izquierdo);
            proyector.set_margen_derecho(cfg.margen_derecho);
            proyector.set_margen_superior(cfg.margen_superior);
            proyector.set_margen_inferior(cfg.margen_inferior);

            ui.set_default_bg_type(SharedString::from(&cfg.default_bg_type));
            ui.set_default_bg_idx(cfg.default_bg_idx);
            let tema = cfg
                .tema
                .unwrap_or_else(|| TemaInterfaz::desde_flags(cfg.tema_oscuro, false));
            ui.global::<Theme>()
                .set_is_dark(tema != TemaInterfaz::Blanco);
            ui.global::<Theme>()
                .set_is_black(tema == TemaInterfaz::Negro);
            ui.invoke_actualizar_paleta_widgets();
            ui.set_auto_proyectar_inicio(cfg.auto_proyectar_inicio);
            ui.set_libreoffice_listo(libreoffice_disponible());
            ui.set_gemini_api_key(SharedString::from(&cfg.gemini_api_key));
            ui.set_temp_gemini_api_key(SharedString::from(&cfg.gemini_api_key));

            ui.set_previa_oculta(cfg.previa_oculta);
            ui.set_previa_flotante(cfg.previa_flotante);
            if let Some([alto, x, y, ancho]) = cfg.previa_medidas {
                ui.set_previa_alto(alto);
                ui.set_previa_x(x);
                ui.set_previa_y(y);
                ui.set_previa_ancho(ancho);
            }

            ui.set_acerca_version(SharedString::from(env!("CARGO_PKG_VERSION")));
            let accel_texto = match DECODIFICADOR_HW.as_deref() {
                Some(nombre) => format!("Aceleración por hardware activa ({})", nombre),
                None => "Decodificación por software (sin aceleración de hardware)".to_string(),
            };
            ui.set_acerca_aceleracion(SharedString::from(accel_texto));

            // Restaurar galería de imágenes en la UI
            {
                let st = state.lock().unwrap();

                let images_b: Vec<_> = load_gallery_images(&image_cache, &st.biblias_image_paths)
                    .into_iter()
                    .flatten()
                    .collect();
                let images_c: Vec<_> = load_gallery_images(&image_cache, &st.cantos_image_paths)
                    .into_iter()
                    .flatten()
                    .collect();

                if !images_b.is_empty() {
                    ui.set_biblias_image_data(ModelRc::from(Rc::new(VecModel::from(images_b))));
                    ui.set_biblias_selected_img(cfg.biblias_selected_img);
                    if let Some(img) = load_image_fondo_cached(
                        &image_cache_fondo,
                        st.biblias_image_paths
                            .get(cfg.biblias_selected_img as usize)
                            .map(|s| s.as_str())
                            .unwrap_or(""),
                    ) {
                        ui.set_biblias_bg_image(img);
                        ui.set_biblias_has_image(true);
                    }
                }
                if !images_c.is_empty() {
                    ui.set_cantos_image_data(ModelRc::from(Rc::new(VecModel::from(images_c))));
                    ui.set_cantos_selected_img(cfg.cantos_selected_img);
                    if let Some(img) = load_image_fondo_cached(
                        &image_cache_fondo,
                        st.cantos_image_paths
                            .get(cfg.cantos_selected_img as usize)
                            .map(|s| s.as_str())
                            .unwrap_or(""),
                    ) {
                        ui.set_cantos_bg_image(img);
                        ui.set_cantos_has_image(true);
                    }
                }

                if !st.biblias_video_paths.is_empty() {
                    let gal_b = construir_video_gallery(&st.biblias_video_paths, &image_cache);
                    ui.set_biblias_video_gallery(ModelRc::from(Rc::new(VecModel::from(gal_b))));
                    ui.set_biblias_video_path(SharedString::from(cfg.biblias_video_path.as_str()));
                    ui.set_biblias_selected_vid(cfg.biblias_selected_vid);
                }
                if !st.cantos_video_paths.is_empty() {
                    let gal_c = construir_video_gallery(&st.cantos_video_paths, &image_cache);
                    ui.set_cantos_video_gallery(ModelRc::from(Rc::new(VecModel::from(gal_c))));
                    ui.set_cantos_video_path(SharedString::from(cfg.cantos_video_path.as_str()));
                    ui.set_cantos_selected_vid(cfg.cantos_selected_vid);
                }
            }
            // refresh_multimedia();
            //  refresh_videos();

            // Función auxiliar para construir y guardar ConfigApp desde el estado actual
            let build_and_save_config = {
                let state_cfg = Arc::clone(&state);
                let mm_cfg = Arc::clone(&multimedia_state);
                let vs_cfg = Arc::clone(&video_state);
                let roles_cfg = Arc::clone(&roles_pantallas);
                let ui_cfg = ui.as_weak();
                let udd = user_data_dir_cfg.clone();
                move || {
                    let ui = match ui_cfg.upgrade() {
                        Some(u) => u,
                        None => return,
                    };
                    let st = state_cfg.lock().unwrap();
                    let mm = mm_cfg.read().unwrap();
                    let vs = vs_cfg.read().unwrap();
                    let fc_b = ui.get_biblias_font_color();
                    let fc_c = ui.get_cantos_font_color();
                    let cfg = ConfigApp {
                        biblias_image_paths: st.biblias_image_paths.clone(),
                        cantos_image_paths: st.cantos_image_paths.clone(),
                        biblias_video_paths: st.biblias_video_paths.clone(),
                        cantos_video_paths: st.cantos_video_paths.clone(),
                        biblias_selected_img: ui.get_biblias_selected_img(),
                        cantos_selected_img: ui.get_cantos_selected_img(),
                        biblias_selected_vid: ui.get_biblias_selected_vid(),
                        cantos_selected_vid: ui.get_cantos_selected_vid(),
                        biblias_video_path: ui.get_biblias_video_path().to_string(),
                        cantos_video_path: ui.get_cantos_video_path().to_string(),
                        biblias_bg_type: ui.get_biblias_bg_type().to_string(),
                        cantos_bg_type: ui.get_cantos_bg_type().to_string(),
                        biblias_font_color: [fc_b.red(), fc_b.green(), fc_b.blue()],
                        cantos_font_color: [fc_c.red(), fc_c.green(), fc_c.blue()],
                        biblias_fondo_opacity: ui.get_biblias_fondo_opacity(),
                        cantos_fondo_opacity: ui.get_cantos_fondo_opacity(),
                        biblias_font_scale: ui.get_biblias_font_scale(),
                        cantos_font_scale: ui.get_cantos_font_scale(),
                        proyeccion_font_family: ui.get_proyeccion_font_family().to_string(),
                        multimedia_paths: mm.iter().map(|m| m.path.clone()).collect(),
                        multimedia_names: mm.iter().map(|m| m.name.clone()).collect(),
                        multimedia_aspectos: mm.iter().map(|m| m.aspecto.clone()).collect(),
                        video_paths: vs.iter().map(|v| v.path.clone()).collect(),
                        video_names: vs.iter().map(|v| v.name.clone()).collect(),
                        video_loops: vs.iter().map(|v| v.is_loop).collect(),
                        margen_izquierdo: ui.get_margen_izquierdo(),
                        margen_derecho: ui.get_margen_derecho(),
                        margen_superior: ui.get_margen_superior(),
                        margen_inferior: ui.get_margen_inferior(),
                        default_bg_type: ui.get_default_bg_type().to_string(),
                        default_bg_idx: ui.get_default_bg_idx(),
                        tema_oscuro: ui.global::<Theme>().get_is_dark(),
                        tema: Some(TemaInterfaz::desde_flags(
                            ui.global::<Theme>().get_is_dark(),
                            ui.global::<Theme>().get_is_black(),
                        )),
                        pantallas_roles: roles_cfg
                            .lock()
                            .unwrap()
                            .iter()
                            .map(|(k, v)| (*k, *v))
                            .collect(),
                        auto_proyectar_inicio: ui.get_auto_proyectar_inicio(),
                        gemini_api_key: ui.get_gemini_api_key().to_string(),
                        previa_oculta: ui.get_previa_oculta(),
                        previa_flotante: ui.get_previa_flotante(),
                        previa_medidas: Some([
                            ui.get_previa_alto(),
                            ui.get_previa_x(),
                            ui.get_previa_y(),
                            ui.get_previa_ancho(),
                        ]),
                    };
                    guardar_config(&udd, &cfg);
                }
            };

            // ── Pantalla pequeña de previsualización ─────────────────────────────────
            let previa = previa::Previa::new(
                &ui,
                &proyector,
                &medidor_win,
                &segunda_pantalla,
                &video_player,
                &modo_en_vivo,
            );
            previa.refrescar();
            {
                let state_prev = Arc::clone(&state);
                let previa = Rc::clone(&previa);
                ui.on_previsualizar_estrofa(move |texto, referencia| {
                    let mut referencia = referencia.to_string();
                    if !referencia.is_empty() {
                        let sigla = state_prev.lock().unwrap().get_sigla_actual();
                        if !sigla.is_empty() {
                            referencia = format!("{referencia}  |  {sigla}");
                        }
                    }
                    previa.mostrar_texto(&texto, &referencia, false);
                });
            }
            {
                let previa = Rc::clone(&previa);
                let guardar = build_and_save_config.clone();
                ui.on_previa_cambiada(move || {
                    guardar();
                    previa.refrescar();
                });
            }

            // Ahora sí se puede usar build_and_save_config en márgenes
            {
                let previa = Rc::clone(&previa);
                let p_weak2 = proyector.as_weak();
                let bsc_margenes = build_and_save_config.clone();
                ui.on_actualizar_margenes(move |izq, der, sup, inf| {
                    if let Some(p) = p_weak2.upgrade() {
                        p.set_margen_izquierdo(izq);
                        p.set_margen_derecho(der);
                        p.set_margen_superior(sup);
                        p.set_margen_inferior(inf);
                    }
                    previa.refrescar_luego();
                    bsc_margenes();
                });
            }

            {
                let bsc_tema = build_and_save_config.clone();
                ui.on_notificar_cambio_tema(move |_is_dark| {
                    bsc_tema();
                });
            }

            // refresh_multimedia();
            // refresh_videos();
            // ── Inicialización de versiones y libros ─────────────────────────────────
            {
                let st = state.lock().unwrap();
                let versiones_slint: Vec<SharedString> = st
                    .versiones
                    .iter()
                    .map(|v| SharedString::from(&v.nombre_completo))
                    .collect();
                ui.set_bible_versions(ModelRc::from(Rc::new(VecModel::from(versiones_slint))));
                if let Some(primera) = st.versiones.first() {
                    ui.set_current_bible_version(SharedString::from(&primera.nombre_completo));
                }
                let libros = st.get_libros_biblia();
                let libros_slint: Vec<BookInfo> = libros
                    .into_iter()
                    .map(|l| BookInfo {
                        id: l.id,
                        nombre: SharedString::from(l.nombre),
                        capitulos: l.capitulos,
                    })
                    .collect();
                ui.set_bible_books(ModelRc::from(Rc::new(VecModel::from(libros_slint))));
            }

            // ── Cargar cantos ────────────────────────────────────────────────────────
            let cargar_cantos = {
                let ui_handle = ui.as_weak();
                let state_clone = Arc::clone(&state);
                move |busqueda: String| {
                    let ui = ui_handle.unwrap();
                    let estado = state_clone.lock().unwrap();
                    let fav_ids = estado.get_favoritos_ids_cantos();
                    let cantos_db = if busqueda.is_empty() {
                        estado.get_all_cantos()
                    } else {
                        estado.get_cantos_filtrados(&busqueda)
                    };
                    let mut cantos_slint: Vec<Canto> = cantos_db
                        .into_iter()
                        .map(|c| {
                            let is_fav = fav_ids.contains(&c.id);
                            Canto {
                                id: c.id,
                                titulo: SharedString::from(c.titulo),
                                letra: SharedString::from(""),
                                favorito: is_fav,
                            }
                        })
                        .collect();
                    if cantos_slint.is_empty() {
                        cantos_slint.push(Canto {
                            id: 0,
                            titulo: SharedString::from("Click derecho para agregar canto"),
                            letra: SharedString::from(""),
                            favorito: false,
                        });
                    }
                    ui.set_cantos(ModelRc::from(Rc::new(VecModel::from(cantos_slint))));
                    let favs = estado.get_all_favoritos();
                    actualizar_favoritos(&ui, favs);
                }
            };
            cargar_cantos(String::new());

            {
                let ui_handle = ui.as_weak();
                let state_clone = Arc::clone(&state);
                let busqueda_secuencia = Arc::new(std::sync::atomic::AtomicU64::new(0));
                ui.on_buscar_cantos(move |t| {
                    let busqueda = t.to_string();
                    let ui_t = ui_handle.clone();
                    let state_t = Arc::clone(&state_clone);
                    // Cada búsqueda reclama un número de secuencia. Si el resultado
                    // llega cuando ya hay una búsqueda más reciente, se descarta en
                    // vez de pisar la UI con datos viejos (esto causaba la lista de
                    // cantos/letras en blanco de forma intermitente al escribir rápido
                    // o al navegar justo mientras una búsqueda vieja seguía en curso).
                    let seq_arc = Arc::clone(&busqueda_secuencia);
                    seq_arc.fetch_add(1, Ordering::SeqCst);
                    let mi_seq = seq_arc.load(Ordering::SeqCst);
                    thread::spawn(move || {
                        let cantos_slint = {
                            let estado = state_t.lock().unwrap();
                            let fav_ids = estado.get_favoritos_ids_cantos();
                            let cantos_db = if busqueda.is_empty() {
                                estado.get_all_cantos()
                            } else {
                                estado.get_cantos_filtrados(&busqueda)
                            };
                            let mut lista: Vec<Canto> = cantos_db
                                .into_iter()
                                .map(|c| {
                                    let is_fav = fav_ids.contains(&c.id);
                                    Canto {
                                        id: c.id,
                                        titulo: SharedString::from(c.titulo),
                                        letra: SharedString::from(""),
                                        favorito: is_fav,
                                    }
                                })
                                .collect();
                            if lista.is_empty() {
                                lista.push(Canto {
                                    id: 0,
                                    titulo: SharedString::from("Click derecho para agregar canto"),
                                    letra: SharedString::from(""),
                                    favorito: false,
                                });
                            }
                            lista
                        };
                        let _ = slint::invoke_from_event_loop(move || {
                            if seq_arc.load(Ordering::SeqCst) != mi_seq {
                                return;
                            }
                            if let Some(ui) = ui_t.upgrade() {
                                ui.set_cantos(ModelRc::from(Rc::new(VecModel::from(cantos_slint))));
                            }
                        });
                    });
                });
            }

            // ── Seleccionar canto ────────────────────────────────────────────────────
            {
                let ui_handle = ui.as_weak();
                let state_clone = Arc::clone(&state);
                let cb_lib = Arc::clone(&current_biblia_libro);
                let cb_cap = Arc::clone(&current_biblia_capitulo);
                ui.on_seleccionar_canto(move |id| {
                    if id <= 0 {
                        return;
                    }
                    *cb_lib.lock().unwrap() = -1;
                    *cb_cap.lock().unwrap() = -1;
                    let ui = ui_handle.unwrap();
                    let estado = state_clone.lock().unwrap();
                    ui.set_elemento_seleccionado(SharedString::from(estado.get_canto_titulo(id)));
                    let diapos: Vec<DiapositivaUI> = estado
                        .get_canto_diapositivas(id)
                        .iter()
                        .map(diapositiva_a_ui)
                        .collect();
                    ui.set_scroll_to_y(0.0);
                    ui.set_estrofas_actuales(ModelRc::from(Rc::new(VecModel::from(diapos))));
                    ui.set_active_estrofa_index(-1);
                    ui.set_preview_estrofa_index(-1);
                    ui.set_scroll_to_y(0.0);
                    ui.invoke_focus_panel();
                });
            }

            // ── Guardar canto ────────────────────────────────────────────────────────
            {
                let state_clone = Arc::clone(&state);
                let state_clone2 = Arc::clone(&state);
                let c_clone = cargar_cantos.clone();
                let ui_handle = ui.as_weak();
                let p_handle = proyector.as_weak();
                let sp_guardar = Arc::clone(&segunda_pantalla);
                let medidor_gc = medidor_win.as_weak();
                let modo_vivo_gc = Arc::clone(&modo_en_vivo);
                let bloqueo_gc = Arc::clone(&bloqueo_estilos);
                let previa = Rc::clone(&previa);
                ui.on_guardar_canto(move |id, titulo, letra| {
                    previa.refrescar_luego();
                    let guardado_ok = {
                        let estado = state_clone.lock().unwrap();
                        if id == -1 {
                            estado.add_canto(&titulo, &letra)
                        } else {
                            estado.update_canto(id, &titulo, &letra)
                        }
                    };
                    if !guardado_ok {
                        // No refrescamos con datos posiblemente inconsistentes;
                        // el canto conserva su contenido anterior.
                        mostrar_aviso(
                            &ui_handle,
                            "No se pudo guardar el canto. Inténtalo de nuevo",
                        );
                        return;
                    }
                    c_clone(String::new());
                    if id != -1 {
                        let ui = ui_handle.unwrap();
                        let p = p_handle.unwrap();
                        let estado = state_clone2.lock().unwrap();
                        let titulo_guardado = estado.get_canto_titulo(id);
                        let titulo_en_panel = ui.get_elemento_seleccionado().to_string();
                        let es_canto_activo = titulo_en_panel == titulo.to_string()
                            || titulo_en_panel == titulo_guardado;
                        if es_canto_activo {
                            // Solo se toca el proyector si hay un canto en vivo; con una imagen,
                            // video, PDF o versículo en pantalla, el texto quedaría encima.
                            let canto_en_vivo = !bloqueo_gc.load(Ordering::Acquire)
                                && modo_vivo_gc.lock().unwrap().as_str() == "cantos";
                            let nuevas_diapos = estado.get_canto_diapositivas(id);
                            let diapos_slint: Vec<DiapositivaUI> =
                                nuevas_diapos.iter().map(diapositiva_a_ui).collect();
                            let active_idx = ui.get_active_estrofa_index();
                            ui.set_elemento_seleccionado(SharedString::from(&titulo_guardado));
                            ui.set_estrofas_actuales(ModelRc::from(Rc::new(VecModel::from(
                                diapos_slint.clone(),
                            ))));
                            let idx =
                                if active_idx >= 0 && (active_idx as usize) < diapos_slint.len() {
                                    active_idx as usize
                                } else {
                                    // Sin una estrofa en vivo no hay nada que cambiar en pantalla.
                                    return;
                                };
                            let info_screen = *sp_guardar.lock().unwrap();
                            let (screen_w, screen_h) = area_proyeccion(&p, info_screen);
                            let (m_izq, m_der, m_sup, m_inf) = (
                                ui.get_margen_izquierdo(),
                                ui.get_margen_derecho(),
                                ui.get_margen_superior(),
                                ui.get_margen_inferior(),
                            );
                            let texto_nuevo = diapos_slint[idx].texto.clone();
                            let scale = ui.get_cantos_font_scale();
                            let medidor = medidor_gc.unwrap();
                            let font_size = calcular_font_size_canto(
                                &medidor,
                                &texto_nuevo,
                                screen_w,
                                screen_h,
                                scale,
                                m_izq,
                                m_der,
                                m_sup,
                                m_inf,
                                &ui.get_proyeccion_font_family(),
                            );
                            if canto_en_vivo {
                                p.set_texto_proyeccion(texto_nuevo);
                                p.set_tamano_letra(font_size);
                                p.set_referencia(SharedString::from(""));
                            }
                        }
                    }
                });
            }

            {
                let state_clone = Arc::clone(&state);
                let c_clone = cargar_cantos.clone();
                ui.on_eliminar_canto(move |id| {
                    state_clone.lock().unwrap().delete_canto(id);
                    c_clone(String::new());
                });
            }

            {
                let ui_handle = ui.as_weak();
                ui.on_abrir_formulario_nuevo(move || {
                    let ui = ui_handle.unwrap();
                    ui.set_form_id(-1);
                    ui.set_form_titulo(SharedString::from(""));
                    ui.set_form_letra(SharedString::from(""));
                    ui.set_mostrar_formulario(true);
                });
            }

            {
                let ui_handle = ui.as_weak();
                let state_clone = Arc::clone(&state);
                ui.on_abrir_formulario_editar(move |id, _titulo| {
                    let ui = ui_handle.unwrap();
                    let estado = state_clone.lock().unwrap();
                    let diapos = estado.get_canto_diapositivas(id);
                    let letra_completa = diapos
                        .iter()
                        .map(|d| d.texto.clone())
                        .collect::<Vec<_>>()
                        .join("\n\n");
                    ui.set_form_id(id);
                    ui.set_form_titulo(SharedString::from(estado.get_canto_titulo(id)));
                    ui.set_form_letra(SharedString::from(letra_completa));
                    ui.set_mostrar_formulario(true);
                });
            }

            {
                let ui_handle = ui.as_weak();
                ui.on_confirmar_eliminar_canto(move |id, titulo| {
                    let ui = ui_handle.unwrap();
                    ui.set_menu_canto_id(id);
                    ui.set_menu_canto_titulo(titulo);
                    ui.set_mostrar_confirmar_eliminar(true);
                });
            }

            // ── Abrir proyector ──────────────────────────────────────────────────────
            {
                let p_handle = proyector.as_weak();
                let sp_clone = Arc::clone(&segunda_pantalla);
                let pa = Arc::clone(&proyector_abierto); // ← agregar
                let roles_abrir = Arc::clone(&roles_pantallas);
                ui.on_abrir_proyector(move || {
                    let p = p_handle.unwrap();
                    // El proyector pudo conectarse después de iniciar la app.
                    actualizar_pantalla_proyeccion(&sp_clone, &roles_abrir);
                    let info = *sp_clone.lock().unwrap();
                    let pa = Arc::clone(&pa);
                    slint::spawn_local(async move {
                        if let Err(error) = projector_window::prepare(p.window()).await {
                            eprintln!("No se pudo configurar la ventana de proyección: {error}");
                            return;
                        }
                        #[cfg(target_os = "windows")]
                        {
                            let target = info.map(|(x, y, _, _)| (x, y));
                            if let Err(error) = projector_window::fullscreen_on_monitor(p.window(), target) {
                                eprintln!("No se pudo desplegar el proyector a pantalla completa: {error}");
                                return;
                            }
                            p.show().unwrap();
                            // Showing the window can refresh native styles; enforce the
                            // physical monitor bounds and topmost position afterwards too.
                            if let Err(error) = projector_window::fullscreen_on_monitor(p.window(), target) {
                                eprintln!("No se pudo ajustar la pantalla completa del proyector: {error}");
                            }
                        }
                        #[cfg(not(target_os = "windows"))]
                        {
                            if let Some((x, y, width, height)) = info {
                                p.show().unwrap();
                                mover_proyector_a_pantalla(p.as_weak(), x, y, width, height);
                            } else {
                                p.show().unwrap();
                                let p_weak = p.as_weak();
                                thread::spawn(move || {
                                    thread::sleep(std::time::Duration::from_millis(100));
                                    let _ = slint::invoke_from_event_loop(move || {
                                        if let Some(p) = p_weak.upgrade() {
                                            p.window().set_maximized(true);
                                        }
                                    });
                                });
                            }
                        }
                        pa.store(true, Ordering::Release);
                    })
                    .unwrap();
                });
            }

            // ── Ajustar la letra al tamaño real de la ventana de proyección ──────────
            {
                let ui_h = ui.as_weak();
                let p_h = proyector.as_weak();
                let medidor_h = medidor_win.as_weak();
                let sp = Arc::clone(&segunda_pantalla);
                let previa = Rc::clone(&previa);
                proyector.on_area_cambiada(move || {
                    previa.refrescar_luego();
                    let (Some(ui), Some(p), Some(medidor)) =
                        (ui_h.upgrade(), p_h.upgrade(), medidor_h.upgrade())
                    else {
                        return;
                    };
                    video_web::ajustar(p.window());
                    let info = *sp.lock().unwrap();
                    ajustar_letra_proyectada(&ui, &p, &medidor, info);
                });
            }

            // ── Proyectar estrofa ────────────────────────────────────────────────────
            {
                let p_handle = proyector.as_weak();
                let state_clone = Arc::clone(&state);
                let ui_h = ui.as_weak();
                let vp = Arc::clone(&video_player);
                let vp_lib_estrofa = Arc::clone(&biblioteca_video_player);

                let last_modo = Arc::clone(&modo_en_vivo);
                let sp = Arc::clone(&segunda_pantalla);
                let bloqueo = Arc::clone(&bloqueo_estilos);
                let overlay_e = Arc::clone(&overlay_estado);
                let medidor_pe = medidor_win.as_weak();

                let previa = Rc::clone(&previa);
                ui.on_proyectar_estrofa(move |texto, referencia| {
                    let p = p_handle.unwrap();
                    let ui_local = ui_h.unwrap();

                    ui_local.set_is_video_projecting(false);
                    // Solo detenemos el video de BIBLIOTECA (si estaba sonando uno).
                    // El video de FONDO (vp) NO se toca aquí: así sigue reproduciéndose
                    // en bucle sin pausarse al cambiar de estrofa/versículo.
                    vp_lib_estrofa.lock().unwrap().detener();
                    detener_video_web(&p);
                    dejar_pdf(&ui_local);
                    p.set_mostrar_video_biblioteca(false);
                    p.set_biblioteca_video_frame(slint::Image::default());
                    bloqueo.store(false, Ordering::Release);

                    p.set_texto_proyeccion(texto.clone());
                    {
                        let mut e = overlay_e.lock().unwrap();
                        e.video_activo = false;
                        e.texto = texto.to_string();
                    }

                    let mut ref_str = referencia.to_string();
                    if !ref_str.is_empty() {
                        let sigla = state_clone.lock().unwrap().get_sigla_actual();
                        if !sigla.is_empty() {
                            ref_str = format!("{}  |  {}", ref_str, sigla);
                        }
                    }
                    p.set_referencia(SharedString::from(ref_str.clone()));

                    {
                        let mut e = overlay_e.lock().unwrap();
                        e.referencia = ref_str.clone();
                    }

                    let tiene_referencia = !ref_str.is_empty();
                    let info = *sp.lock().unwrap();
                    let (screen_w, screen_h) = area_proyeccion(&p, info);
                    let scale = if tiene_referencia {
                        ui_local.get_biblias_font_scale()
                    } else {
                        ui_local.get_cantos_font_scale()
                    };
                    let (m_izq, m_der, m_sup, m_inf) = (
                        ui_local.get_margen_izquierdo(),
                        ui_local.get_margen_derecho(),
                        ui_local.get_margen_superior(),
                        ui_local.get_margen_inferior(),
                    );
                    let medidor = medidor_pe.unwrap();
                    let font_size = if tiene_referencia {
                        calcular_font_size_versiculo(
                            &medidor,
                            &texto,
                            screen_w,
                            screen_h,
                            scale,
                            m_izq,
                            m_der,
                            m_sup,
                            m_inf,
                            &ui_local.get_proyeccion_font_family(),
                        )
                    } else {
                        calcular_font_size_canto(
                            &medidor,
                            &texto,
                            screen_w,
                            screen_h,
                            scale,
                            m_izq,
                            m_der,
                            m_sup,
                            m_inf,
                            &ui_local.get_proyeccion_font_family(),
                        )
                    };
                    p.set_tamano_letra(font_size);
                    let modo_actual = if tiene_referencia {
                        "biblias"
                    } else {
                        "cantos"
                    };
                    let mut l_modo = last_modo.lock().unwrap();
                    // Una imagen, un video o un PDF detienen el fondo: hay que volver a iniciarlo.
                    let forzar_video =
                        *l_modo != modo_actual || vp.lock().unwrap().pipeline.is_none();
                    *l_modo = modo_actual.to_string();
                    drop(l_modo);
                    aplicar_estilos(&ui_local, &p, &vp, modo_actual, forzar_video);
                    actualizar_overlay_estilos(
                        &ui_local,
                        &state_clone,
                        &overlay_e,
                        modo_actual,
                        ui_local.get_overlay_solo_texto(),
                    );
                    previa.mostrar_texto(&texto, &ref_str, true);
                });
            }

            // ── Búsqueda bíblica (sugerencias) ──────────────────────────────────────
            {
                let ui_h = ui.as_weak();
                ui.on_libro_coincide(|nombre, busqueda| libro_coincide(&nombre, &busqueda));
                let ui_l = ui.as_weak();
                ui.on_hay_libros(move |busqueda| {
                    ui_l.upgrade().is_some_and(|ui| {
                        ui.get_bible_books()
                            .iter()
                            .any(|libro| libro_coincide(&libro.nombre, &busqueda))
                    })
                });
                ui.on_bible_search_changed(move |query| {
                    let ui = ui_h.unwrap();
                    // Al buscar otro libro se vuelve de los capítulos a la lista filtrada.
                    if libro_de_busqueda(&query)
                        != normalizar(&ui.get_selected_bible_book().nombre)
                    {
                        ui.set_show_bible_chapters(false);
                    }
                    if let Some((_, sug)) = buscar_libro_inteligente(&query) {
                        if sug.to_lowercase() != query.to_lowercase() {
                            ui.set_bible_search_suggestion(SharedString::from(sug));
                            return;
                        }
                    }
                    ui.set_bible_search_suggestion(SharedString::from(""));
                });
            }

            {
                let ui_h = ui.as_weak();
                ui.on_bible_book_selected(move |book| {
                    let ui = ui_h.unwrap();
                    let mut filas = Vec::new();
                    let mut fila_actual = Vec::with_capacity(5);
                    for i in 1..=book.capitulos {
                        fila_actual.push(i);
                        if fila_actual.len() == 5 || i == book.capitulos {
                            let capitulos =
                                std::mem::replace(&mut fila_actual, Vec::with_capacity(5));
                            filas.push(ChapterRow {
                                caps: ModelRc::from(Rc::new(VecModel::from(capitulos))),
                            });
                        }
                    }
                    ui.set_chapter_rows(ModelRc::from(Rc::new(VecModel::from(filas))));
                });
            }

            // ── Seleccionar capítulo ─────────────────────────────────────────────────
            {
                let ui_h = ui.as_weak();
                let state_clone = Arc::clone(&state);
                let cb_lib = Arc::clone(&current_biblia_libro);
                let cb_cap = Arc::clone(&current_biblia_capitulo);
                ui.on_bible_chapter_selected(move |cap| {
                    let ui = ui_h.unwrap();
                    let book = ui.get_selected_bible_book();
                    *cb_lib.lock().unwrap() = book.id;
                    *cb_cap.lock().unwrap() = cap;
                    let titulo = format!("{} {}", book.nombre, cap);
                    ui.set_elemento_seleccionado(SharedString::from(&titulo));
                    let state_t = Arc::clone(&state_clone);
                    let ui_t = ui.as_weak();
                    let titulo2 = titulo.clone();
                    thread::spawn(move || {
                        let (versiculos, fav_refs) = {
                            let mut estado = state_t.lock().unwrap();
                            (
                                estado.get_capitulo(book.id, cap),
                                estado.get_favoritos_refs_versiculos_actual(),
                            )
                        };
                        let _ = slint::invoke_from_event_loop(move || {
                            let ui = ui_t.unwrap();
                            let diapos: Vec<DiapositivaUI> = versiculos
                                .iter()
                                .map(|v| versiculo_a_ui_fav(v, &fav_refs, &titulo2))
                                .collect();
                            ui.set_scroll_to_y(0.0);
                            ui.set_estrofas_actuales(ModelRc::from(Rc::new(VecModel::from(
                                diapos.clone(),
                            ))));
                            ui.set_active_estrofa_index(0);
                            ui.set_preview_estrofa_index(-1);
                            ui.set_scroll_to_y(0.0);
                            if !diapos.is_empty() {
                                ui.invoke_proyectar_estrofa(
                                    diapos[0].texto.clone(),
                                    SharedString::from(format!("{}:{}", titulo2, diapos[0].orden)),
                                );
                            }
                            ui.invoke_focus_panel();
                        });
                    });
                });
            }

            // ── Búsqueda bíblica aceptada ────────────────────────────────────────────
            {
                let ui_h = ui.as_weak();
                let state_clone = Arc::clone(&state);
                let cb_lib = Arc::clone(&current_biblia_libro);
                let cb_cap = Arc::clone(&current_biblia_capitulo);
                ui.on_bible_search_accepted(move |query| {
                    let ui = ui_h.unwrap();
                    let q = query.to_string();
                    // OPT-1: RE_BUSQUEDA ya está compilado; cero overhead aquí
                    if let Some(caps) = RE_BUSQUEDA.captures(&q) {
                        let book_query = &caps[1];
                        let capitulo: i32 = caps[2].parse().unwrap_or(1);
                        let versiculo_obj: i32 =
                            caps.get(3).map_or(1, |m| m.as_str().parse().unwrap_or(1));
                        if let Some((libro_id, nombre_real)) = buscar_libro_inteligente(book_query)
                        {
                            *cb_lib.lock().unwrap() = libro_id;
                            *cb_cap.lock().unwrap() = capitulo;
                            let titulo = format!("{} {}", nombre_real, capitulo);
                            ui.set_elemento_seleccionado(SharedString::from(&titulo));
                            ui.set_selected_bible_book(BookInfo {
                                id: libro_id,
                                nombre: SharedString::from(&nombre_real),
                                capitulos: 0,
                            });
                            let state_t = Arc::clone(&state_clone);
                            let ui_t = ui.as_weak();
                            thread::spawn(move || {
                                let (versiculos, fav_refs) = {
                                    let mut estado = state_t.lock().unwrap();
                                    (
                                        estado.get_capitulo(libro_id, capitulo),
                                        estado.get_favoritos_refs_versiculos_actual(),
                                    )
                                };
                                let _ = slint::invoke_from_event_loop(move || {
                                    let ui = ui_t.unwrap();
                                    let mut target_index = 0i32;
                                    let diapos: Vec<DiapositivaUI> = versiculos
                                        .iter()
                                        .enumerate()
                                        .map(|(i, v)| {
                                            if v.versiculo == versiculo_obj {
                                                target_index = i as i32;
                                            }
                                            versiculo_a_ui_fav(v, &fav_refs, &titulo)
                                        })
                                        .collect();
                                    ui.set_estrofas_actuales(ModelRc::from(Rc::new(
                                        VecModel::from(diapos.clone()),
                                    )));
                                    ui.set_active_estrofa_index(target_index);
                                    ui.set_preview_estrofa_index(-1);
                                    ui.invoke_mostrar_versiculo(target_index);
                                    if (target_index as usize) < diapos.len() {
                                        let text = diapos[target_index as usize].texto.clone();
                                        let ord = diapos[target_index as usize].orden.clone();
                                        ui.invoke_proyectar_estrofa(
                                            text,
                                            SharedString::from(format!("{}:{}", titulo, ord)),
                                        );
                                    }
                                    ui.invoke_focus_panel();
                                });
                            });
                            ui.set_bible_search_suggestion(SharedString::from(""));
                        }
                    }
                });
            }

            // ── Previsualización bíblica (Shift+Enter) ───────────────────────────────
            {
                let ui_h = ui.as_weak();
                let state_clone = Arc::clone(&state);
                let cb_lib = Arc::clone(&current_biblia_libro);
                let cb_cap = Arc::clone(&current_biblia_capitulo);
                ui.on_bible_search_preview(move |query| {
                    let ui = ui_h.unwrap();
                    let q = query.to_string();
                    if let Some(caps) = RE_BUSQUEDA.captures(&q) {
                        let book_query = &caps[1];
                        let capitulo: i32 = caps[2].parse().unwrap_or(1);
                        let versiculo_obj: i32 =
                            caps.get(3).map_or(1, |m| m.as_str().parse().unwrap_or(1));
                        if let Some((libro_id, nombre_real)) = buscar_libro_inteligente(book_query)
                        {
                            *cb_lib.lock().unwrap() = libro_id;
                            *cb_cap.lock().unwrap() = capitulo;
                            let titulo = format!("{} {}", nombre_real, capitulo);
                            ui.set_elemento_seleccionado(SharedString::from(&titulo));
                            ui.set_selected_bible_book(BookInfo {
                                id: libro_id,
                                nombre: SharedString::from(&nombre_real),
                                capitulos: 0,
                            });
                            let state_t = Arc::clone(&state_clone);
                            let ui_t = ui.as_weak();
                            thread::spawn(move || {
                                let (versiculos, fav_refs) = {
                                    let mut estado = state_t.lock().unwrap();
                                    (
                                        estado.get_capitulo(libro_id, capitulo),
                                        estado.get_favoritos_refs_versiculos_actual(),
                                    )
                                };
                                let _ = slint::invoke_from_event_loop(move || {
                                    let ui = ui_t.unwrap();
                                    let mut target_index = 0i32;
                                    let diapos: Vec<DiapositivaUI> = versiculos
                                        .iter()
                                        .enumerate()
                                        .map(|(i, v)| {
                                            if v.versiculo == versiculo_obj {
                                                target_index = i as i32;
                                            }
                                            versiculo_a_ui_fav(v, &fav_refs, &titulo)
                                        })
                                        .collect();
                                    if let Some(d) = diapos.get(target_index as usize) {
                                        ui.invoke_previsualizar_estrofa(
                                            d.texto.clone(),
                                            SharedString::from(format!("{}:{}", titulo, d.orden)),
                                        );
                                    }
                                    ui.set_estrofas_actuales(ModelRc::from(Rc::new(
                                        VecModel::from(diapos),
                                    )));
                                    ui.set_active_estrofa_index(-1); // ← AGREGAR: evita el falso "EN VIVO" en la preview
                                    ui.set_preview_estrofa_index(target_index);
                                    ui.invoke_mostrar_versiculo(target_index);
                                    // ⚠️ SIN invoke_proyectar_estrofa → segunda pantalla intacta
                                    ui.invoke_focus_panel();
                                });
                            });
                            ui.set_bible_search_suggestion(SharedString::from(""));
                        }
                    }
                });
            }

            // ── Cambio de versión bíblica ────────────────────────────────────────────
            {
                let ui_h = ui.as_weak();
                let state_clone = Arc::clone(&state);
                let cb_lib = Arc::clone(&current_biblia_libro);
                let cb_cap = Arc::clone(&current_biblia_capitulo);
                ui.on_bible_version_changed(move |version_name| {
                    let ui = ui_h.unwrap();
                    let lib = *cb_lib.lock().unwrap();
                    let cap = *cb_cap.lock().unwrap();
                    let mut versiculos_nuevos = Vec::new();
                    let mut nombre_libro = String::new();
                    {
                        let mut estado = state_clone.lock().unwrap();
                        estado.set_version_by_name(version_name.as_str());
                        if lib != -1 && cap != -1 {
                            versiculos_nuevos = estado.get_capitulo(lib, cap);
                            let libros = estado.get_libros_biblia();
                            if let Some(l) = libros.iter().find(|b| b.id == lib) {
                                nombre_libro = l.nombre.clone();
                            }
                        }
                    }
                    if lib != -1 && cap != -1 && !versiculos_nuevos.is_empty() {
                        let active_idx = ui.get_active_estrofa_index();
                        let current_elem = ui.get_elemento_seleccionado().to_string();
                        let titulo = if !nombre_libro.is_empty() {
                            format!("{} {}", nombre_libro, cap)
                        } else if !current_elem.is_empty() && !current_elem.starts_with(' ') {
                            current_elem
                        } else {
                            let book_name = ui.get_selected_bible_book().nombre.to_string();
                            if !book_name.is_empty() {
                                format!("{} {}", book_name, cap)
                            } else {
                                format!("Capítulo {}", cap)
                            }
                        };
                        ui.set_elemento_seleccionado(SharedString::from(&titulo));
                        let fav_refs = state_clone
                            .lock()
                            .unwrap()
                            .get_favoritos_refs_versiculos_actual();
                        let diapos: Vec<DiapositivaUI> = versiculos_nuevos
                            .iter()
                            .map(|v| versiculo_a_ui_fav(v, &fav_refs, &titulo))
                            .collect();
                        ui.set_estrofas_actuales(ModelRc::from(Rc::new(VecModel::from(
                            diapos.clone(),
                        ))));
                        if active_idx >= 0 && (active_idx as usize) < diapos.len() {
                            let texto_nuevo = diapos[active_idx as usize].texto.clone();
                            let orden = diapos[active_idx as usize].orden.clone();
                            ui.invoke_proyectar_estrofa(
                                texto_nuevo,
                                SharedString::from(format!("{}:{}", titulo, orden)),
                            );
                        }
                    }
                    ui.invoke_focus_panel();
                });
            }

            // ── Sync estilos ─────────────────────────────────────────────────────────
            {
                let ui_h = ui.as_weak();
                let p_h = proyector.as_weak();
                let vp = Arc::clone(&video_player);
                let sp = Arc::clone(&segunda_pantalla);
                let bloqueo = Arc::clone(&bloqueo_estilos);
                let modo_vivo = Arc::clone(&modo_en_vivo);
                let bsc_estilos = build_and_save_config.clone();
                let medidor_se = medidor_win.as_weak();
                let state_sync = Arc::clone(&state);
                let overlay_sync = Arc::clone(&overlay_estado);
                let previa = Rc::clone(&previa);
                ui.on_sync_estilos(move || {
                    previa.refrescar_luego();
                    let ui = ui_h.unwrap();
                    let p = p_h.unwrap();
                    if bloqueo.load(Ordering::Acquire) {
                        return;
                    }
                    let modo = ui.get_modal_tab();
                    let en_vivo = modo_vivo.lock().unwrap().clone();
                    if en_vivo.is_empty() || en_vivo != modo.as_str() {
                        bsc_estilos(); // igual se guarda para que aplique al proyectar
                        return;
                    }
                    aplicar_estilos(&ui, &p, &vp, modo.as_str(), true);
                    actualizar_overlay_estilos(
                        &ui,
                        &state_sync,
                        &overlay_sync,
                        modo.as_str(),
                        ui.get_overlay_solo_texto(),
                    );
                    let active_idx = ui.get_active_estrofa_index();
                    if active_idx >= 0 {
                        let estrofas = ui.get_estrofas_actuales();
                        let idx = active_idx as usize;
                        if idx < estrofas.row_count() {
                            if let Some(d) = estrofas.row_data(idx) {
                                let texto = d.texto.to_string();
                                let referencia = p.get_referencia().to_string();
                                let tiene_ref = !referencia.is_empty();
                                let info = *sp.lock().unwrap();
                                let (sw, sh) = area_proyeccion(&p, info);
                                let scale = if modo == "biblias" {
                                    ui.get_biblias_font_scale()
                                } else {
                                    ui.get_cantos_font_scale()
                                };
                                let (m_izq, m_der, m_sup, m_inf) = (
                                    ui.get_margen_izquierdo(),
                                    ui.get_margen_derecho(),
                                    ui.get_margen_superior(),
                                    ui.get_margen_inferior(),
                                );
                                let medidor = medidor_se.unwrap();
                                let base_size = if tiene_ref {
                                    calcular_font_size_versiculo(
                                        &medidor,
                                        &texto,
                                        sw,
                                        sh,
                                        scale,
                                        m_izq,
                                        m_der,
                                        m_sup,
                                        m_inf,
                                        &ui.get_proyeccion_font_family(),
                                    )
                                } else {
                                    calcular_font_size_canto(
                                        &medidor,
                                        &texto,
                                        sw,
                                        sh,
                                        scale,
                                        m_izq,
                                        m_der,
                                        m_sup,
                                        m_inf,
                                        &ui.get_proyeccion_font_family(),
                                    )
                                };
                                p.set_tamano_letra(base_size);
                            }
                        }
                    }
                    bsc_estilos();
                });
            }

            // ── Sync font scale ──────────────────────────────────────────────────────
            {
                let ui_h = ui.as_weak();
                let p_h = proyector.as_weak();
                let sp = Arc::clone(&segunda_pantalla);
                let _modo_vivo = Arc::clone(&modo_en_vivo);
                let bsc_font = build_and_save_config.clone();
                let medidor_sfs = medidor_win.as_weak();
                let previa = Rc::clone(&previa);
                ui.on_sync_font_scale(move || {
                    previa.refrescar_luego();
                    let ui = ui_h.unwrap();
                    let p = p_h.unwrap();
                    let active_idx = ui.get_active_estrofa_index();
                    if active_idx < 0 {
                        return;
                    }
                    let estrofas = ui.get_estrofas_actuales();
                    let idx = active_idx as usize;
                    if idx >= estrofas.row_count() {
                        return;
                    }
                    if let Some(d) = estrofas.row_data(idx) {
                        let texto = d.texto.to_string();
                        let referencia = p.get_referencia().to_string();
                        let tiene_ref = !referencia.is_empty();
                        let info = *sp.lock().unwrap();
                        let (sw, sh) = area_proyeccion(&p, info);
                        let modo = ui.get_modal_tab();
                        let scale = if modo == "biblias" {
                            ui.get_biblias_font_scale()
                        } else {
                            ui.get_cantos_font_scale()
                        };
                        let (m_izq, m_der, m_sup, m_inf) = (
                            ui.get_margen_izquierdo(),
                            ui.get_margen_derecho(),
                            ui.get_margen_superior(),
                            ui.get_margen_inferior(),
                        );
                        let medidor = medidor_sfs.unwrap();
                        let base_size = if tiene_ref {
                            calcular_font_size_versiculo(
                                &medidor,
                                &texto,
                                sw,
                                sh,
                                scale,
                                m_izq,
                                m_der,
                                m_sup,
                                m_inf,
                                &ui.get_proyeccion_font_family(),
                            )
                        } else {
                            calcular_font_size_canto(
                                &medidor,
                                &texto,
                                sw,
                                sh,
                                scale,
                                m_izq,
                                m_der,
                                m_sup,
                                m_inf,
                                &ui.get_proyeccion_font_family(),
                            )
                        };
                        p.set_tamano_letra(base_size);
                    }
                    bsc_font();
                });
            }

            // ── Cambio de fuente (GLOBAL: aplica sin importar la pestaña activa) ────
            {
                let ui_h = ui.as_weak();
                let p_h = proyector.as_weak();
                let sp = Arc::clone(&segunda_pantalla);
                let modo_vivo = Arc::clone(&modo_en_vivo);
                let bsc_fuente = build_and_save_config.clone();
                let medidor_cf = medidor_win.as_weak();
                let previa = Rc::clone(&previa);
                ui.on_cambiar_fuente_proyeccion(move |fuente| {
                    previa.refrescar_luego();
                    let ui = ui_h.unwrap();
                    let p = p_h.unwrap();
                    p.set_text_font_family(fuente.clone());

                    let modo_actual = modo_vivo.lock().unwrap().clone();
                    if !modo_actual.is_empty() {
                        let active_idx = ui.get_active_estrofa_index();
                        if active_idx >= 0 {
                            let estrofas = ui.get_estrofas_actuales();
                            let idx = active_idx as usize;
                            if idx < estrofas.row_count() {
                                if let Some(d) = estrofas.row_data(idx) {
                                    let texto = d.texto.to_string();
                                    let referencia = p.get_referencia().to_string();
                                    let tiene_ref = !referencia.is_empty();
                                    let info = *sp.lock().unwrap();
                                    let (sw, sh) = area_proyeccion(&p, info);
                                    let scale = if modo_actual == "biblias" {
                                        ui.get_biblias_font_scale()
                                    } else {
                                        ui.get_cantos_font_scale()
                                    };
                                    let (m_izq, m_der, m_sup, m_inf) = (
                                        ui.get_margen_izquierdo(),
                                        ui.get_margen_derecho(),
                                        ui.get_margen_superior(),
                                        ui.get_margen_inferior(),
                                    );
                                    let medidor = medidor_cf.unwrap();
                                    let base_size = if tiene_ref {
                                        calcular_font_size_versiculo(
                                            &medidor, &texto, sw, sh, scale, m_izq, m_der, m_sup,
                                            m_inf, &fuente,
                                        )
                                    } else {
                                        calcular_font_size_canto(
                                            &medidor, &texto, sw, sh, scale, m_izq, m_der, m_sup,
                                            m_inf, &fuente,
                                        )
                                    };
                                    p.set_tamano_letra(base_size);
                                }
                            }
                        }
                    }
                    bsc_fuente();
                });
            }

            // ── Galería (imágenes y vídeos de fondo) ─────────────────────────────────
            {
                let ui_h = ui.as_weak();
                let state_gal = Arc::clone(&state);
                let img_cache = Arc::clone(&image_cache);
                let img_cache_fondo = Arc::clone(&image_cache_fondo);
                let bsc_galeria = build_and_save_config.clone();
                let thumb_tx_gal = thumb_tx.clone(); // ← AQUÍ, afuera
                let user_data_dir_cfg_gal = user_data_dir_cfg.clone(); // ← AQUÍ, afuera
                ui.on_agregar_a_galeria(move |tipo| {
                    let ui = ui_h.unwrap();
                    let tipo_str = tipo.to_string();
                    let es_video = tipo_str.ends_with("-vid");
                    let dialog = if es_video {
                        rfd::FileDialog::new()
                            .add_filter("Videos", &["mp4", "mov", "mkv", "webm"])
                            .pick_file()
                    } else {
                        rfd::FileDialog::new()
                            .add_filter("Imágenes", &["png", "jpg", "jpeg", "webp"])
                            .pick_file()
                    };
                    if let Some(path) = dialog {
                        let path_str = path.to_string_lossy().to_string();
                        let mut estado = state_gal.lock().unwrap();
                        if tipo_str == "biblias-img" {
                            if let Some(img_fondo) =
                                load_image_fondo_cached(&img_cache_fondo, &path_str)
                            {
                                estado.biblias_image_paths.push(path_str.clone());
                                let idx = estado.biblias_image_paths.len() as i32 - 1;
                                let paths_copia: Vec<String> = estado.biblias_image_paths.clone();
                                drop(estado);
                                let images: Vec<slint::Image> = paths_copia
                                    .iter()
                                    .filter_map(|p| load_image_cached(&img_cache, p))
                                    .collect();
                                ui.set_biblias_image_data(ModelRc::from(Rc::new(VecModel::from(
                                    images,
                                ))));
                                ui.set_biblias_selected_img(idx);
                                ui.set_biblias_bg_image(img_fondo);
                                ui.set_biblias_has_image(true);
                                ui.set_biblias_bg_type(SharedString::from("imagen"));
                                ui.invoke_sync_estilos();
                                bsc_galeria();
                            }
                        } else if tipo_str == "cantos-img" {
                            if let Some(img_fondo) =
                                load_image_fondo_cached(&img_cache_fondo, &path_str)
                            {
                                estado.cantos_image_paths.push(path_str.clone());
                                let idx = estado.cantos_image_paths.len() as i32 - 1;
                                let paths_copia: Vec<String> = estado.cantos_image_paths.clone();
                                drop(estado);
                                let images: Vec<slint::Image> = paths_copia
                                    .iter()
                                    .filter_map(|p| load_image_cached(&img_cache, p))
                                    .collect();
                                ui.set_cantos_image_data(ModelRc::from(Rc::new(VecModel::from(
                                    images,
                                ))));
                                ui.set_cantos_selected_img(idx);
                                ui.set_cantos_bg_image(img_fondo);
                                ui.set_cantos_has_image(true);
                                ui.set_cantos_bg_type(SharedString::from("imagen"));
                                ui.invoke_sync_estilos();
                                bsc_galeria();
                            }
                        } else if tipo_str == "biblias-vid" {
                            estado.biblias_video_paths.push(path_str.clone());
                            let idx = estado.biblias_video_paths.len() as i32 - 1;
                            let paths_copia = estado.biblias_video_paths.clone();
                            drop(estado);
                            ui.set_biblias_video_gallery(ModelRc::from(Rc::new(VecModel::from(
                                construir_video_gallery(&paths_copia, &img_cache),
                            ))));
                            ui.set_biblias_selected_vid(idx);
                            ui.set_biblias_video_path(SharedString::from(&path_str));
                            ui.set_biblias_bg_type(SharedString::from("video"));
                            ui.invoke_sync_estilos();
                            bsc_galeria();

                            let tx_g = thumb_tx_gal.clone();
                            let udd_g = user_data_dir_cfg_gal.clone();
                            let path_g = path_str.clone();
                            thread::spawn(move || {
                                if let Some(dynimg) =
                                    obtener_o_crear_miniatura_video(&path_g, &udd_g, 160)
                                {
                                    let rgba = dynimg.to_rgba8();
                                    let (w, h) = (rgba.width(), rgba.height());
                                    let raw = rgba.into_raw();
                                    let _ = tx_g.send((path_g, w, h, raw));
                                }
                            });
                        } else if tipo_str == "cantos-vid" {
                            estado.cantos_video_paths.push(path_str.clone());
                            let idx = estado.cantos_video_paths.len() as i32 - 1;
                            let paths_copia = estado.cantos_video_paths.clone();
                            drop(estado);
                            ui.set_cantos_video_gallery(ModelRc::from(Rc::new(VecModel::from(
                                construir_video_gallery(&paths_copia, &img_cache),
                            ))));
                            ui.set_cantos_selected_vid(idx);
                            ui.set_cantos_video_path(SharedString::from(&path_str));
                            ui.set_cantos_bg_type(SharedString::from("video"));
                            ui.invoke_sync_estilos();
                            bsc_galeria();

                            let tx_g = thumb_tx_gal.clone();
                            let udd_g = user_data_dir_cfg_gal.clone();
                            let path_g = path_str.clone();
                            thread::spawn(move || {
                                if let Some(dynimg) =
                                    obtener_o_crear_miniatura_video(&path_g, &udd_g, 160)
                                {
                                    let rgba = dynimg.to_rgba8();
                                    let (w, h) = (rgba.width(), rgba.height());
                                    let raw = rgba.into_raw();
                                    let _ = tx_g.send((path_g, w, h, raw));
                                }
                            });
                        }
                    }
                });
            }

            {
                let ui_h = ui.as_weak();
                let state_sel = Arc::clone(&state);
                let _img_cache = Arc::clone(&image_cache); // unused but keeping binding to avoid cascading changes if it's used further down. Wait, I can just remove it or prefix with _
                let img_cache_fondo = Arc::clone(&image_cache_fondo);
                ui.on_seleccionar_galeria_item(move |tipo, idx| {
                    let ui = ui_h.unwrap();
                    let tipo_str = tipo.to_string();
                    let idx_u = idx as usize;

                    // Extraemos solo lo necesario y soltamos el candado de `state`
                    // ANTES de llamar a invoke_sync_estilos, que internamente
                    // vuelve a intentar tomar ese mismo candado (bsc_estilos).
                    enum Accion {
                        ImgBiblias(String),
                        ImgCantos(String),
                        VidBiblias(String),
                        VidCantos(String),
                        Nada,
                    }
                    let accion = {
                        let estado = state_sel.lock().unwrap();
                        if tipo_str == "biblias-img" {
                            estado
                                .biblias_image_paths
                                .get(idx_u)
                                .cloned()
                                .map(Accion::ImgBiblias)
                                .unwrap_or(Accion::Nada)
                        } else if tipo_str == "cantos-img" {
                            estado
                                .cantos_image_paths
                                .get(idx_u)
                                .cloned()
                                .map(Accion::ImgCantos)
                                .unwrap_or(Accion::Nada)
                        } else if tipo_str == "biblias-vid" {
                            estado
                                .biblias_video_paths
                                .get(idx_u)
                                .cloned()
                                .map(Accion::VidBiblias)
                                .unwrap_or(Accion::Nada)
                        } else if tipo_str == "cantos-vid" {
                            estado
                                .cantos_video_paths
                                .get(idx_u)
                                .cloned()
                                .map(Accion::VidCantos)
                                .unwrap_or(Accion::Nada)
                        } else {
                            Accion::Nada
                        }
                    }; // 🔓 candado liberado aquí

                    match accion {
                        Accion::ImgBiblias(p) => {
                            if let Some(img) = load_image_fondo_cached(&img_cache_fondo, &p) {
                                ui.set_biblias_selected_img(idx);
                                ui.set_biblias_bg_image(img);
                                ui.set_biblias_has_image(true);
                                ui.set_biblias_bg_type(SharedString::from("imagen"));
                                ui.invoke_sync_estilos();
                            }
                        }
                        Accion::ImgCantos(p) => {
                            if let Some(img) = load_image_fondo_cached(&img_cache_fondo, &p) {
                                ui.set_cantos_selected_img(idx);
                                ui.set_cantos_bg_image(img);
                                ui.set_cantos_has_image(true);
                                ui.set_cantos_bg_type(SharedString::from("imagen"));
                                ui.invoke_sync_estilos();
                            }
                        }
                        Accion::VidBiblias(p) => {
                            ui.set_biblias_selected_vid(idx);
                            ui.set_biblias_video_path(SharedString::from(p.as_str()));
                            ui.set_biblias_bg_type(SharedString::from("video"));
                            ui.invoke_sync_estilos();
                        }
                        Accion::VidCantos(p) => {
                            ui.set_cantos_selected_vid(idx);
                            ui.set_cantos_video_path(SharedString::from(p.as_str()));
                            ui.set_cantos_bg_type(SharedString::from("video"));
                            ui.invoke_sync_estilos();
                        }
                        Accion::Nada => {}
                    }
                });
            }

            {
                let ui_h = ui.as_weak();
                let state_del = Arc::clone(&state);
                let img_cache = Arc::clone(&image_cache);
                let bsc_del_gal = build_and_save_config.clone();
                ui.on_eliminar_galeria_item(move |tipo, idx| {
                    let ui = ui_h.unwrap();
                    let mut estado = state_del.lock().unwrap();
                    let tipo_str = tipo.to_string();
                    let idx_u = idx as usize;
                    if tipo_str == "biblias-img" && idx_u < estado.biblias_image_paths.len() {
                        // Invalida del caché la imagen eliminada
                        let removed = estado.biblias_image_paths.remove(idx_u);
                        img_cache.lock().unwrap().remove(&removed);
                        if estado.biblias_image_paths.is_empty() {
                            drop(estado);
                            ui.set_biblias_image_data(ModelRc::from(Rc::new(VecModel::<
                                slint::Image,
                            >::from(
                                vec![]
                            ))));
                            ui.set_biblias_has_image(false);
                            ui.set_biblias_bg_type(SharedString::from("negro"));
                            ui.invoke_sync_estilos();
                            bsc_del_gal();
                        } else {
                            let paths: Vec<slint::Image> = estado
                                .biblias_image_paths
                                .iter()
                                .filter_map(|p| load_image_cached(&img_cache, p))
                                .collect();
                            drop(estado);
                            ui.set_biblias_image_data(ModelRc::from(Rc::new(VecModel::from(
                                paths,
                            ))));
                            ui.set_biblias_selected_img(0);
                            ui.invoke_seleccionar_galeria_item(
                                SharedString::from("biblias-img"),
                                0,
                            );
                            bsc_del_gal();
                        }
                    } else if tipo_str == "cantos-img" && idx_u < estado.cantos_image_paths.len() {
                        let removed = estado.cantos_image_paths.remove(idx_u);
                        img_cache.lock().unwrap().remove(&removed);
                        if estado.cantos_image_paths.is_empty() {
                            drop(estado);
                            ui.set_cantos_image_data(ModelRc::from(Rc::new(VecModel::<
                                slint::Image,
                            >::from(
                                vec![]
                            ))));
                            ui.set_cantos_has_image(false);
                            ui.set_cantos_bg_type(SharedString::from("negro"));
                            ui.invoke_sync_estilos();
                            bsc_del_gal();
                        } else {
                            let paths: Vec<slint::Image> = estado
                                .cantos_image_paths
                                .iter()
                                .filter_map(|p| load_image_cached(&img_cache, p))
                                .collect();
                            drop(estado);
                            ui.set_cantos_image_data(ModelRc::from(Rc::new(VecModel::from(paths))));
                            ui.set_cantos_selected_img(0);
                            ui.invoke_seleccionar_galeria_item(SharedString::from("cantos-img"), 0);
                            bsc_del_gal();
                        }
                    } else if tipo_str == "biblias-vid" && idx_u < estado.biblias_video_paths.len()
                    {
                        estado.biblias_video_paths.remove(idx_u);
                        let paths_copia = estado.biblias_video_paths.clone();
                        let is_empty = paths_copia.is_empty();
                        drop(estado);
                        ui.set_biblias_video_gallery(ModelRc::from(Rc::new(VecModel::from(
                            construir_video_gallery(&paths_copia, &img_cache),
                        ))));
                        if is_empty {
                            ui.set_biblias_bg_type(SharedString::from("negro"));
                            ui.invoke_sync_estilos();
                        }
                        bsc_del_gal();
                    } else if tipo_str == "cantos-vid" && idx_u < estado.cantos_video_paths.len() {
                        estado.cantos_video_paths.remove(idx_u);
                        let paths_copia = estado.cantos_video_paths.clone();
                        let is_empty = paths_copia.is_empty();
                        drop(estado);
                        ui.set_cantos_video_gallery(ModelRc::from(Rc::new(VecModel::from(
                            construir_video_gallery(&paths_copia, &img_cache),
                        ))));
                        if is_empty {
                            ui.set_cantos_bg_type(SharedString::from("negro"));
                            ui.invoke_sync_estilos();
                        }
                        bsc_del_gal();
                    }
                });
            }

            // ── Multimedia (imágenes proyectables) ───────────────────────────────────
            let refresh_multimedia = {
                let ui_handle = ui.as_weak();
                let state_arc = Arc::clone(&multimedia_state);
                let img_cache = Arc::clone(&image_cache);
                let img_cache_fondo = Arc::clone(&image_cache_fondo);
                move || {
                    let ui = ui_handle.unwrap();
                    let items = state_arc.read().unwrap();

                    let paths: Vec<String> = items.iter().map(|i| i.path.clone()).collect();
                    // Reuse thumbnails already owned by the UI instead of decoding
                    // the whole library again when one item is added or removed.
                    let existing: HashMap<String, slint::Image> = ui
                        .get_multimedia_items()
                        .iter()
                        .map(|item| (item.path.to_string(), item.img))
                        .collect();
                    let thumbnails = load_gallery_images_reusing(&img_cache, &paths, &existing);

                    let slint_items: Vec<MediaItem> = items
                        .iter()
                        .enumerate()
                        .map(|(i, item)| {
                            let img = thumbnails.get(i).cloned().flatten().unwrap_or_default();
                            MediaItem {
                                id: i as i32,
                                nombre: SharedString::from(&item.name),
                                path: SharedString::from(&item.path),
                                img,
                                aspecto: SharedString::from(&item.aspecto),
                                is_loop: false,
                            }
                        })
                        .collect();
                    ui.set_multimedia_items(ModelRc::from(Rc::new(VecModel::from(slint_items))));

                    let sel = ui.get_selected_media_idx();
                    if sel >= 0 && (sel as usize) < items.len() {
                        if let Some(img_prev) = load_image_preview_cached(
                            &img_cache_fondo,
                            &items[sel as usize].path,
                            preview_resolution::height(ui.get_image_preview_resolution()),
                        ) {
                            ui.set_selected_media_full_img(img_prev);
                        }
                    }
                }
            };

            {
                let multi_state = Arc::clone(&multimedia_state);
                let refresh_clone = refresh_multimedia.clone();
                let bsc_add_multi = build_and_save_config.clone();
                ui.on_agregar_multimedia(move || {
                    if let Some(path) = rfd::FileDialog::new()
                        .add_filter("Imágenes", &["png", "jpg", "jpeg", "webp"])
                        .pick_file()
                    {
                        let file_name = path
                            .file_name()
                            .unwrap_or_default()
                            .to_string_lossy()
                            .to_string();
                        let path_str = path.to_string_lossy().to_string();
                        multi_state.write().unwrap().push(MediaData {
                            path: path_str,
                            name: file_name,
                            aspecto: "centro".to_string(),
                            is_loop: false,
                        });
                        refresh_clone();
                        bsc_add_multi();
                    }
                });
            }

            // ── PDF ──────────────────────────────────────────────────────────────────
            {
                let ui_pdf = ui.as_weak();
                let state_pdf = Arc::clone(&pdf_state);
                let udd_pdf = user_data_dir_cfg.clone();

                {
                    let ui_rol = ui.as_weak();
                    let roles_clone = Arc::clone(&roles_pantallas);
                    ui.on_asignar_rol_pantalla(move |id_pantalla, nuevo_rol| {
                        let ui = ui_rol.unwrap();
                        {
                            let mut roles = roles_clone.lock().unwrap();
                            if nuevo_rol > 0 {
                                roles.retain(|_, r| *r != nuevo_rol);
                            }
                            if nuevo_rol == 0 {
                                roles.remove(&id_pantalla);
                            } else {
                                roles.insert(id_pantalla, nuevo_rol);
                            }
                        }
                        let actuales = ui.get_pantallas_detectadas();
                        let nuevas: Vec<ScreenInfo> = {
                            let roles = roles_clone.lock().unwrap();
                            (0..actuales.row_count())
                                .filter_map(|i| actuales.row_data(i))
                                .map(|mut p| {
                                    p.rol = *roles.get(&p.id).unwrap_or(&0);
                                    p
                                })
                                .collect()
                        };
                        ui.set_pantallas_detectadas(ModelRc::from(Rc::new(VecModel::from(nuevas))));
                        ui.set_cambios_pendientes(true);
                    });
                }

                {
                    let ui_h = ui.as_weak();
                    let bsc_ap = build_and_save_config.clone();
                    let p_ap = proyector.as_weak();
                    let sp_ap = Arc::clone(&segunda_pantalla);
                    let roles_ap = Arc::clone(&roles_pantallas);
                    ui.on_aplicar_cambios_pantallas(move || {
                        let ui = ui_h.unwrap();
                        bsc_ap();
                        ui.set_cambios_pendientes(false);
                        actualizar_pantalla_proyeccion(&sp_ap, &roles_ap);
                        // Si ya se está proyectando, pasa al monitor elegido.
                        if p_ap.upgrade().is_some_and(|p| p.window().is_visible()) {
                            ui.invoke_abrir_proyector();
                        }
                    });
                }

                // ── Detección de pantallas para Stage Display ────────────────────────────
                {
                    let ui_h = ui.as_weak();
                    let roles_clone = Arc::clone(&roles_pantallas);
                    let bsc_pant = build_and_save_config.clone();
                    ui.on_abrir_modal_pantallas(move || {
                        let ui = ui_h.unwrap();
                        let detectadas = match pantallas::detectar() {
                            Ok(lista) => lista,
                            Err(e) => {
                                println!("No se pudieron detectar pantallas: {}", e);
                                Vec::new()
                            }
                        };

                        // Si todavía no hay NINGÚN rol asignado, aplica una configuración
                        // por defecto sensata: primaria = Operador, siguiente = Proyector,
                        // siguiente = Stage Display. Así nunca aparece "sin asignar" cuando
                        // ya hay un uso implícito obvio (ej. laptop + 1 monitor externo).
                        {
                            let mut roles = roles_clone.lock().unwrap();
                            if roles.is_empty() && !detectadas.is_empty() {
                                let mut siguiente_rol = 1;
                                if let Some((idx, _)) =
                                    detectadas.iter().enumerate().find(|(_, d)| d.is_primary)
                                {
                                    roles.insert(idx as i32, siguiente_rol);
                                    siguiente_rol += 1;
                                }
                                for (idx, d) in detectadas.iter().enumerate() {
                                    if d.is_primary {
                                        continue;
                                    }
                                    if siguiente_rol > 3 {
                                        break;
                                    }
                                    roles.insert(idx as i32, siguiente_rol);
                                    siguiente_rol += 1;
                                }
                            }
                        }

                        let pantallas: Vec<ScreenInfo> = {
                            let roles = roles_clone.lock().unwrap();
                            detectadas
                                .iter()
                                .enumerate()
                                .map(|(i, d)| {
                                    let id = i as i32;
                                    ScreenInfo {
                                        id,
                                        nombre: SharedString::from(format!("Pantalla {}", i + 1)),
                                        x: d.x,
                                        y: d.y,
                                        width: d.width as i32,
                                        height: d.height as i32,
                                        es_primaria: d.is_primary,
                                        rol: *roles.get(&id).unwrap_or(&0),
                                    }
                                })
                                .collect()
                        };

                        ui.set_pantallas_detectadas(ModelRc::from(Rc::new(VecModel::from(
                            pantallas,
                        ))));
                        ui.set_cambios_pendientes(false);
                        bsc_pant();
                    });
                }

                // ── Identificar pantallas: abre un número grande en cada monitor físico ──
                {
                    let ui_h = ui.as_weak();
                    let windows_holder = Rc::clone(&identificar_windows);
                    let timer_holder = Rc::clone(&identificar_timer);

                    ui.on_identificar_pantallas(move || {
                        let ui = ui_h.unwrap();
                        ui.set_identificando_pantallas(true);

                        // Cierra explícitamente ventanas de una identificación anterior
                        for w in windows_holder.borrow_mut().drain(..) {
                            let _ = w.hide();
                        }

                        let pantallas = ui.get_pantallas_detectadas();
                        let mut nuevas_ventanas = Vec::new();

                        for i in 0..pantallas.row_count() {
                            if let Some(p) = pantallas.row_data(i) {
                                if let Ok(w) = IdentifyWindow::new() {
                                    w.set_numero_pantalla(i as i32 + 1);

                                    // Presionar ESC en cualquiera de las ventanas cierra todas
                                    let ui_esc = ui_h.clone();
                                    let windows_esc = Rc::clone(&windows_holder);
                                    let timer_esc = Rc::clone(&timer_holder);
                                    w.on_cerrar_solicitado(move || {
                                        *timer_esc.borrow_mut() = None; // cancela el auto-cierre pendiente
                                        for w in windows_esc.borrow_mut().drain(..) {
                                            let _ = w.hide();
                                        }
                                        if let Some(ui) = ui_esc.upgrade() {
                                            ui.set_identificando_pantallas(false);
                                        }
                                    });

                                    let _ = w.show();
                                    w.window()
                                        .set_position(slint::PhysicalPosition::new(p.x, p.y));
                                    w.window().set_size(slint::PhysicalSize::new(
                                        p.width as u32,
                                        p.height as u32,
                                    ));
                                    w.invoke_enfocar_pantalla(); // necesario para que capture la tecla ESC
                                    nuevas_ventanas.push(w);
                                }
                            }
                        }
                        *windows_holder.borrow_mut() = nuevas_ventanas;

                        // Auto-cierre después de 4 segundos si el usuario no presiona ESC
                        let ui_t = ui_h.clone();
                        let windows_t = Rc::clone(&windows_holder);
                        let timer = slint::Timer::default();
                        timer.start(
                            slint::TimerMode::SingleShot,
                            std::time::Duration::from_secs(4),
                            move || {
                                for w in windows_t.borrow_mut().drain(..) {
                                    let _ = w.hide();
                                }
                                if let Some(ui) = ui_t.upgrade() {
                                    ui.set_identificando_pantallas(false);
                                }
                            },
                        );
                        *timer_holder.borrow_mut() = Some(timer);
                    });
                }

                // ── Salida por IP (overlay OBS) ───────────────────────────────────────────
                let carpeta_obs = state.lock().unwrap().user_data_dir.clone();
                let panel_obs = Arc::new(obs_panel::PanelObs::cargar(&carpeta_obs));
                {
                    let ajustes = panel_obs.ajustes();
                    ui.set_overlay_puerto(ajustes.puerto.into());
                    ui.set_overlay_solo_texto(ajustes.solo_texto);
                    ui.set_overlay_auto_inicio(ajustes.iniciar_con_app);
                    let panel = Arc::clone(&panel_obs);
                    ui.on_toggle_overlay_auto_inicio(move |valor| {
                        panel.cambiar(|a| a.iniciar_con_app = valor);
                    });
                }
                {
                    let ui_h = ui.as_weak();
                    let panel = Arc::clone(&panel_obs);
                    ui.on_abrir_panel_obs(move |pagina| {
                        let puerto = ui_h.unwrap().get_overlay_puerto();
                        // "editor&ver=banner" abre el editor en esa sección.
                        let (pagina, extra) = match pagina.split_once('&') {
                            Some((pagina, extra)) => (pagina, format!("&{extra}")),
                            None => (pagina.as_str(), String::new()),
                        };
                        let url = format!(
                            "http://127.0.0.1:{puerto}/{pagina}#clave={}{extra}",
                            panel.clave()
                        );
                        let ui_h = ui_h.clone();
                        thread::spawn(move || {
                            if !abrir_como_ventana(&url) && webbrowser::open(&url).is_err() {
                                let _ = slint::invoke_from_event_loop(move || {
                                    mostrar_aviso(&ui_h, "No se pudo abrir el navegador");
                                });
                            }
                        });
                    });
                }

                {
                    let state = Arc::clone(&state);
                    panel_obs.usar_biblioteca(move || {
                        let st = state.lock().unwrap();
                        [
                            &st.biblias_image_paths,
                            &st.cantos_image_paths,
                            &st.biblias_video_paths,
                            &st.cantos_video_paths,
                        ]
                        .into_iter()
                        .flatten()
                        .cloned()
                        .collect()
                    });
                }

                {
                    let ui_h = ui.as_weak();
                    let panel = Arc::clone(&panel_obs);
                    ui.on_mostrar_qr_obs(move || {
                        let ui = ui_h.unwrap();
                        ui.set_overlay_qr(imagen_qr(&obs_server::enlace_panel(&panel)));
                    });
                }

                {
                    let ui_h = ui.as_weak();
                    ui.on_abrir_modal_overlay(move || {
                        let ui = ui_h.unwrap();
                        ui.set_overlay_ip_local(obs_server::ip_local().into());
                    });
                }

                {
                    let ui_h = ui.as_weak();
                    let estado_ov = Arc::clone(&overlay_estado);
                    let panel = Arc::clone(&panel_obs);
                    let mut server: Option<obs_server::ServerHandle> = None;
                    ui.on_toggle_servidor_overlay(move || {
                        let ui = ui_h.unwrap();
                        ui.set_overlay_error("".into());
                        if let Some(running) = server.take() {
                            drop(running);
                            ui.set_overlay_servidor_activo(false);
                            return;
                        }
                        let port = match u16::try_from(ui.get_overlay_puerto()) {
                            Ok(port) if port > 0 => port,
                            _ => {
                                ui.set_overlay_error("El puerto debe estar entre 1 y 65535".into());
                                return;
                            }
                        };
                        match obs_server::ServerHandle::start(
                            port,
                            Arc::clone(&estado_ov),
                            Arc::clone(&panel),
                        ) {
                            Ok(running) => {
                                panel.cambiar(|a| a.puerto = port);
                                server = Some(running);
                                ui.set_overlay_servidor_activo(true);
                            }
                            Err(error) => {
                                ui.set_overlay_servidor_activo(false);
                                ui.set_overlay_error(
                                    format!("No se pudo abrir el puerto {port}: {error}").into(),
                                );
                            }
                        }
                    });
                }

                // ── Copiar la URL del overlay al portapapeles (multiplataforma) ─────────
                // Usa `arboard`, que habla directamente con el portapapeles del sistema
                // (Win32/AppKit/X11/Wayland) sin depender de binarios externos como
                // xclip o wl-copy, que pueden no estar instalados en el equipo del usuario.
                {
                    let ui_h = ui.as_weak();
                    let mut clipboard: Option<arboard::Clipboard> = None;
                    let panel = Arc::clone(&panel_obs);
                    ui.on_copiar_url_overlay(move |ruta| {
                        let ui = ui_h.unwrap();
                        let mut url = format!(
                            "http://{}:{}{ruta}",
                            ui.get_overlay_ip_local(),
                            ui.get_overlay_puerto()
                        );
                        if ruta == "/panel" {
                            url += &format!("#clave={}", panel.clave());
                        }
                        let result = (|| {
                            if clipboard.is_none() {
                                clipboard = Some(arboard::Clipboard::new()?);
                            }
                            clipboard.as_mut().unwrap().set_text(url)
                        })();
                        match result {
                            Ok(()) => mostrar_aviso(&ui_h, "URL copiada al portapapeles"),
                            Err(_) => mostrar_aviso(&ui_h, "No se pudo copiar la URL"),
                        }
                    });
                }

                // ── Toggle "Solo texto (sin fondo)" para el overlay de OBS ──────────────
                // Refresca inmediatamente el overlay activo (si hay algo proyectado)
                // para que el cambio se vea al instante en OBS, sin esperar al próximo
                // clic sobre una estrofa.
                {
                    let ui_h = ui.as_weak();
                    let state_ov = Arc::clone(&state);
                    let overlay_ov = Arc::clone(&overlay_estado);
                    let modo_ov = Arc::clone(&modo_en_vivo);
                    let panel = Arc::clone(&panel_obs);
                    ui.on_toggle_overlay_solo_texto(move |valor| {
                        let ui = ui_h.unwrap();
                        panel.cambiar(|a| a.solo_texto = valor);
                        ui.set_overlay_solo_texto(valor);
                        let modo_actual = modo_ov.lock().unwrap().clone();
                        if !modo_actual.is_empty() {
                            actualizar_overlay_estilos(
                                &ui,
                                &state_ov,
                                &overlay_ov,
                                &modo_actual,
                                valor,
                            );
                        }
                    });
                }

                // ── Gestión de bases de datos: Importar / Exportar ───────────────────────
                {
                    let ui_h = ui.as_weak();
                    ui.on_abrir_modal_db(move || {
                        if let Some(ui) = ui_h.upgrade() {
                            ui.set_db_modal_mensaje(SharedString::from(""));
                            ui.set_db_modal_es_error(false);
                        }
                    });
                }

                {
                    let ui_h = ui.as_weak();
                    let state_c = Arc::clone(&state);
                    ui.on_exportar_db_cantos(move || {
                        let dialog = rfd::FileDialog::new()
                            .set_file_name("cantos.db")
                            .add_filter(
                                "Base de datos SQLite (*.db)",
                                &["db", "sqlite", "sqlite3"],
                            );
                        if let Some(dest_path) = dialog.save_file() {
                            let st = state_c.lock().unwrap();
                            match st.exportar_cantos_db(&dest_path) {
                                Ok(_) => {
                                    if let Some(ui) = ui_h.upgrade() {
                                        ui.set_db_modal_es_error(false);
                                        ui.set_db_modal_mensaje(SharedString::from(format!(
                                            "Base de datos de cantos exportada correctamente a: {}",
                                            dest_path
                                                .file_name()
                                                .unwrap_or_default()
                                                .to_string_lossy()
                                        )));
                                    }
                                }
                                Err(e) => {
                                    if let Some(ui) = ui_h.upgrade() {
                                        ui.set_db_modal_es_error(true);
                                        ui.set_db_modal_mensaje(SharedString::from(e));
                                    }
                                }
                            }
                        }
                    });
                }

                {
                    let ui_h = ui.as_weak();
                    let state_c = Arc::clone(&state);
                    ui.on_exportar_db_biblias(move || {
                        let dialog = rfd::FileDialog::new()
                            .set_file_name("biblias.db")
                            .add_filter(
                                "Base de datos SQLite (*.db)",
                                &["db", "sqlite", "sqlite3"],
                            );
                        if let Some(dest_path) = dialog.save_file() {
                            let st = state_c.lock().unwrap();
                            match st.exportar_biblias_db(&dest_path) {
                                Ok(_) => {
                                    if let Some(ui) = ui_h.upgrade() {
                                        ui.set_db_modal_es_error(false);
                                        ui.set_db_modal_mensaje(SharedString::from(format!(
                                "Base de datos de biblias exportada correctamente a: {}",
                                dest_path.file_name().unwrap_or_default().to_string_lossy()
                            )));
                                    }
                                }
                                Err(e) => {
                                    if let Some(ui) = ui_h.upgrade() {
                                        ui.set_db_modal_es_error(true);
                                        ui.set_db_modal_mensaje(SharedString::from(e));
                                    }
                                }
                            }
                        }
                    });
                }

                {
                    let ui_h = ui.as_weak();
                    let state_c = Arc::clone(&state);
                    ui.on_importar_db_cantos(move || {
            let dialog = rfd::FileDialog::new()
                .add_filter("Base de datos SQLite (*.db)", &["db", "sqlite", "sqlite3"]);
            if let Some(src_path) = dialog.pick_file() {
                if let Some(ui) = ui_h.upgrade() {
                    ui.set_is_importing_db(true);
                    ui.set_db_import_status(SharedString::from("Validando estructura de cantos y aplicando índices de optimización..."));
                    ui.set_db_modal_mensaje(SharedString::from(""));
                }
                let ui_t = ui_h.clone();
                let state_t = Arc::clone(&state_c);
                thread::spawn(move || {
                    let resultado = {
                        let mut st = state_t.lock().unwrap();
                        st.importar_cantos_db(&src_path)
                    };
                    let (cantos_slint, favs) = if resultado.is_ok() {
                        let st = state_t.lock().unwrap();
                        let fav_ids = st.get_favoritos_ids_cantos();
                        let cantos_db = st.get_all_cantos();
                        let mut list: Vec<Canto> = cantos_db.into_iter().map(|c| {
                            let is_fav = fav_ids.contains(&c.id);
                            Canto { id: c.id, titulo: SharedString::from(c.titulo), letra: SharedString::from(""), favorito: is_fav }
                        }).collect();
                        if list.is_empty() {
                            list.push(Canto {
                                id: 0,
                                titulo: SharedString::from("Click derecho para agregar canto"),
                                letra: SharedString::from(""),
                                favorito: false,
                            });
                        }
                        let favs = st.get_all_favoritos();
                        (list, favs)
                    } else {
                        (Vec::new(), Vec::new())
                    };

                    let _ = slint::invoke_from_event_loop(move || {
                        if let Some(ui) = ui_t.upgrade() {
                            ui.set_is_importing_db(false);
                            match resultado {
                                Ok(_) => {
                                    ui.set_cantos(ModelRc::from(Rc::new(VecModel::from(cantos_slint))));
                                    actualizar_favoritos(&ui, favs);
                                    ui.set_db_modal_es_error(false);
                                    ui.set_db_modal_mensaje(SharedString::from(
                                        "Base de datos de cantos importada y optimizada con éxito."
                                    ));
                                }
                                Err(e) => {
                                    ui.set_db_modal_es_error(true);
                                    ui.set_db_modal_mensaje(SharedString::from(e));
                                }
                            }
                        }
                    });
                });
            }
        });
                }

                {
                    let ui_h = ui.as_weak();
                    let state_c = Arc::clone(&state);
                    ui.on_importar_easyworship(move || {
                        let Some(origen) = rfd::FileDialog::new()
                            .set_title("Elige Songs.DB de tu copia de EasyWorship")
                            .add_filter("Cantos de EasyWorship (Songs.DB)", &["db", "DB"])
                            .pick_file()
                        else {
                            return;
                        };
                        if let Some(ui) = ui_h.upgrade() {
                            ui.set_is_importing_db(true);
                            ui.set_db_import_status("Leyendo los cantos de EasyWorship...".into());
                            ui.set_db_modal_mensaje("".into());
                        }
                        let ui_t = ui_h.clone();
                        let state_t = Arc::clone(&state_c);
                        thread::spawn(move || {
                            let resultado = easyworship::leer_cantos(&origen).and_then(|cantos| {
                                let st = state_t.lock().unwrap();
                                let resumen = st
                                    .importar_easyworship(&cantos)
                                    .map_err(|e| format!("No se importó ningún canto: {e}"))?;
                                let favs = st.get_favoritos_ids_cantos();
                                let lista: Vec<Canto> = st
                                    .get_all_cantos()
                                    .into_iter()
                                    .map(|c| Canto {
                                        id: c.id,
                                        favorito: favs.contains(&c.id),
                                        titulo: c.titulo.into(),
                                        letra: "".into(),
                                    })
                                    .collect();
                                Ok((resumen, lista))
                            });
                            let _ = ui_t.upgrade_in_event_loop(move |ui| {
                                ui.set_is_importing_db(false);
                                ui.set_db_modal_es_error(resultado.is_err());
                                ui.set_db_modal_mensaje(match resultado {
                                    Ok((resumen, lista)) => {
                                        if resumen.nuevos > 0 {
                                            ui.set_cantos(ModelRc::from(Rc::new(VecModel::from(
                                                lista,
                                            ))));
                                        }
                                        resumen.mensaje().into()
                                    }
                                    Err(error) => error.into(),
                                });
                            });
                        });
                    });
                }

                {
                    let ui_h = ui.as_weak();
                    let state_c = Arc::clone(&state);
                    ui.on_importar_db_biblias(move || {
            let dialog = rfd::FileDialog::new()
                .add_filter("Base de datos SQLite (*.db)", &["db", "sqlite", "sqlite3"]);
            if let Some(src_path) = dialog.pick_file() {
                if let Some(ui) = ui_h.upgrade() {
                    ui.set_is_importing_db(true);
                    ui.set_db_import_status(SharedString::from("Validando estructura de biblias y aplicando índices de optimización..."));
                    ui.set_db_modal_mensaje(SharedString::from(""));
                }
                let ui_t = ui_h.clone();
                let state_t = Arc::clone(&state_c);
                thread::spawn(move || {
                    let resultado = {
                        let mut st = state_t.lock().unwrap();
                        st.importar_biblias_db(&src_path)
                    };
                    let (versiones_slint, primera_version, libros_slint) = if resultado.is_ok() {
                        let st = state_t.lock().unwrap();
                        let v_slint: Vec<SharedString> = st.versiones.iter()
                            .map(|v| SharedString::from(v.nombre_completo.as_str()))
                            .collect();
                        let primera = st.versiones.first().map(|v| SharedString::from(v.nombre_completo.as_str())).unwrap_or_default();
                        let libros = st.get_libros_biblia();
                        let l_slint: Vec<BookInfo> = libros.into_iter()
                            .map(|l| BookInfo { id: l.id, nombre: SharedString::from(l.nombre), capitulos: l.capitulos })
                            .collect();
                        (v_slint, primera, l_slint)
                    } else {
                        (Vec::new(), SharedString::default(), Vec::new())
                    };

                    let _ = slint::invoke_from_event_loop(move || {
                        if let Some(ui) = ui_t.upgrade() {
                            ui.set_is_importing_db(false);
                            match resultado {
                                Ok(_) => {
                                    ui.set_bible_versions(ModelRc::from(Rc::new(VecModel::from(versiones_slint))));
                                    ui.set_current_bible_version(primera_version);
                                    ui.set_bible_books(ModelRc::from(Rc::new(VecModel::from(libros_slint))));
                                    ui.set_db_modal_es_error(false);
                                    ui.set_db_modal_mensaje(SharedString::from(
                                        "Base de datos de biblias importada y optimizada con éxito."
                                    ));
                                }
                                Err(e) => {
                                    ui.set_db_modal_es_error(true);
                                    ui.set_db_modal_mensaje(SharedString::from(e));
                                }
                            }
                        }
                    });
                });
            }
        });
                }

                // ── Integración de Inteligencia Artificial (Google Gemini) ───────────────
                {
                    let ui_h = ui.as_weak();
                    ui.on_click_boton_ia(move || {
                        let ui = match ui_h.upgrade() {
                            Some(u) => u,
                            None => return,
                        };
                        let key = ui.get_gemini_api_key().to_string();
                        if key.trim().is_empty() {
                            ui.set_mostrar_modal_aviso_ia(true);
                        } else {
                            ui.set_ia_status_msg(SharedString::from(""));
                            ui.set_ia_es_error(false);
                            ui.set_mostrar_modal_generar_ia(true);
                        }
                    });
                }

                {
                    let ui_h = ui.as_weak();
                    let bsc_ia = build_and_save_config.clone();
                    ui.on_guardar_gemini_api_key(move |nueva_key| {
                        let ui = match ui_h.upgrade() {
                            Some(u) => u,
                            None => return,
                        };
                        let key_str = nueva_key.to_string().trim().to_string();
                        ui.set_gemini_api_key(SharedString::from(&key_str));
                        ui.set_temp_gemini_api_key(SharedString::from(&key_str));
                        bsc_ia();
                        ui.set_config_ia_es_error(false);
                        ui.set_config_ia_status_msg(SharedString::from(
                            "✓ API Key guardada correctamente",
                        ));
                    });
                }

                {
                    let ui_h = ui.as_weak();
                    let state_ia = Arc::clone(&state);
                    let mm_ia = Arc::clone(&multimedia_state);
                    let img_cache_ia = Arc::clone(&image_cache);
                    let img_cache_fondo_ia = Arc::clone(&image_cache_fondo);
                    let bsc_ia = build_and_save_config.clone();
                    let refresh_mm_ia = refresh_multimedia.clone();

                    ui.on_aplicar_imagen_generada_ia(move |tipo, file_path_str| {
                        let ui = match ui_h.upgrade() {
                            Some(u) => u,
                            None => return,
                        };
                        let path_str = file_path_str.to_string();
                        let tipo_str = tipo.to_string();

                        match tipo_str.as_str() {
                            "cantos" => {
                                let mut estado = state_ia.lock().unwrap();
                                estado.cantos_image_paths.push(path_str.clone());
                                let idx = estado.cantos_image_paths.len() as i32 - 1;
                                let paths_copia = estado.cantos_image_paths.clone();
                                drop(estado);

                                let images: Vec<slint::Image> = paths_copia
                                    .iter()
                                    .filter_map(|p| load_image_cached(&img_cache_ia, p))
                                    .collect();
                                ui.set_cantos_image_data(ModelRc::from(Rc::new(VecModel::from(
                                    images,
                                ))));
                                ui.set_cantos_selected_img(idx);
                                if let Some(img_fondo) =
                                    load_image_fondo_cached(&img_cache_fondo_ia, &path_str)
                                {
                                    ui.set_cantos_bg_image(img_fondo);
                                    ui.set_cantos_has_image(true);
                                    ui.set_cantos_bg_type(SharedString::from("imagen"));
                                    ui.invoke_sync_estilos();
                                }
                                bsc_ia();
                                ui.set_ia_generando(false);
                                ui.set_ia_es_error(false);
                                ui.set_ia_status_msg(SharedString::from(
                                    "¡Imagen lista! Fondo aplicado en Cantos.",
                                ));
                            }
                            "biblias" => {
                                let mut estado = state_ia.lock().unwrap();
                                estado.biblias_image_paths.push(path_str.clone());
                                let idx = estado.biblias_image_paths.len() as i32 - 1;
                                let paths_copia = estado.biblias_image_paths.clone();
                                drop(estado);

                                let images: Vec<slint::Image> = paths_copia
                                    .iter()
                                    .filter_map(|p| load_image_cached(&img_cache_ia, p))
                                    .collect();
                                ui.set_biblias_image_data(ModelRc::from(Rc::new(VecModel::from(
                                    images,
                                ))));
                                ui.set_biblias_selected_img(idx);
                                if let Some(img_fondo) =
                                    load_image_fondo_cached(&img_cache_fondo_ia, &path_str)
                                {
                                    ui.set_biblias_bg_image(img_fondo);
                                    ui.set_biblias_has_image(true);
                                    ui.set_biblias_bg_type(SharedString::from("imagen"));
                                    ui.invoke_sync_estilos();
                                }
                                bsc_ia();
                                ui.set_ia_generando(false);
                                ui.set_ia_es_error(false);
                                ui.set_ia_status_msg(SharedString::from(
                                    "¡Imagen lista! Fondo aplicado en Biblias.",
                                ));
                            }
                            _ => {
                                let timestamp = std::time::SystemTime::now()
                                    .duration_since(std::time::UNIX_EPOCH)
                                    .unwrap_or_default()
                                    .as_secs();
                                let name = format!("IA Informativa {}", timestamp);
                                mm_ia.write().unwrap().push(MediaData {
                                    path: path_str,
                                    name,
                                    aspecto: "centro".to_string(),
                                    is_loop: false,
                                });
                                refresh_mm_ia();
                                bsc_ia();
                                ui.set_active_tab(SharedString::from("imagenes"));
                                ui.set_scroll_to_y(0.0);
                                ui.set_ia_generando(false);
                                ui.set_ia_es_error(false);
                                ui.set_ia_status_msg(SharedString::from(
                                    "¡Imagen lista! Añadida a la sección de Imágenes (IMGS).",
                                ));
                            }
                        }
                    });
                }

                {
                    let ui_h = ui.as_weak();
                    let udd_ia = user_data_dir_cfg.clone();

                    ui.on_generar_imagen_ia(move |tipo, prompt| {
            let ui = match ui_h.upgrade() { Some(u) => u, None => return };
            let prompt_str = prompt.to_string().trim().to_string();
            if prompt_str.is_empty() {
                ui.set_ia_es_error(true);
                ui.set_ia_status_msg(SharedString::from("Por favor ingresa una descripción para la imagen."));
                return;
            }

            let api_key = ui.get_gemini_api_key().to_string().trim().to_string();
            if api_key.is_empty() {
                ui.set_ia_es_error(true);
                ui.set_ia_status_msg(SharedString::from("No hay API Key configurada. Ve a Configuración > Configuración IA."));
                return;
            }

            let tipo_str = tipo.to_string();
            ui.set_ia_generando(true);
            ui.set_ia_es_error(false);
            ui.set_ia_status_msg(SharedString::from("Generando imagen con Google Gemini (Imagen 3)..."));

            let ui_weak = ui.as_weak();
            let udd_c = udd_ia.clone();

            thread::spawn(move || {
                let prompt_final = match tipo_str.as_str() {
                    "cantos" => format!(
                        "Worship lyric background slide for church presentation, 16:9 widescreen, subtle atmospheric cinematic lighting, dark or clean uncluttered center area for song lyric text overlay, no text, no words, no letters, high quality 4k wallpaper, {}",
                        prompt_str
                    ),
                    "biblias" => format!(
                        "Church scripture reading background slide, 16:9 widescreen, elegant subtle reverent texture, gentle soft lighting, dark or muted center space optimized for reading white holy bible text, no text, no typography, high quality, {}",
                        prompt_str
                    ),
                    _ => format!(
                        "Church announcement slide graphic, presentation slide, 16:9 widescreen, clean modern professional composition, vibrant inspiring atmosphere: {}",
                        prompt_str
                    ),
                };

                let res = llamar_gemini_imagen_api(&api_key, &prompt_final);
                match res {
                    Ok(bytes) => {
                        let ia_dir = udd_c.join("fondos_ia");
                        if let Err(e) = std::fs::create_dir_all(&ia_dir) {
                            let err_msg = format!("Error creando carpeta de fondos IA: {}", e);
                            let _ = slint::invoke_from_event_loop(move || {
                                if let Some(ui) = ui_weak.upgrade() {
                                    ui.set_ia_generando(false);
                                    ui.set_ia_es_error(true);
                                    ui.set_ia_status_msg(SharedString::from(err_msg));
                                }
                            });
                            return;
                        }

                        let timestamp = std::time::SystemTime::now()
                            .duration_since(std::time::UNIX_EPOCH)
                            .unwrap_or_default()
                            .as_secs();
                        let file_name = format!("ia_{}_{}.jpg", tipo_str, timestamp);
                        let file_path = ia_dir.join(&file_name);
                        if let Err(e) = std::fs::write(&file_path, &bytes) {
                            let err_msg = format!("Error guardando archivo de imagen: {}", e);
                            let _ = slint::invoke_from_event_loop(move || {
                                if let Some(ui) = ui_weak.upgrade() {
                                    ui.set_ia_generando(false);
                                    ui.set_ia_es_error(true);
                                    ui.set_ia_status_msg(SharedString::from(err_msg));
                                }
                            });
                            return;
                        }

                        let file_path_str = file_path.to_string_lossy().to_string();
                        let tipo_slint = SharedString::from(&tipo_str);
                        let path_slint = SharedString::from(&file_path_str);

                        let _ = slint::invoke_from_event_loop(move || {
                            if let Some(ui) = ui_weak.upgrade() {
                                ui.invoke_aplicar_imagen_generada_ia(tipo_slint, path_slint);
                            }
                        });
                    },
                    Err(e) => {
                        let _ = slint::invoke_from_event_loop(move || {
                            if let Some(ui) = ui_weak.upgrade() {
                                ui.set_ia_generando(false);
                                ui.set_ia_es_error(true);
                                ui.set_ia_status_msg(SharedString::from(format!("Error: {}", e)));
                            }
                        });
                    }
                }
            });
        });
                }

                {
                    let ui_lo = ui.as_weak();
                    ui.on_activar_soporte_pptx(move || {
            let ui = ui_lo.unwrap();
            ui.set_instalando_libreoffice(true);
            ui.set_libreoffice_error(SharedString::from(""));
            let ui_t = ui_lo.clone();
            thread::spawn(move || {
                let resultado = instalar_libreoffice(&ui_t);
                let _ = slint::invoke_from_event_loop(move || {
                    if let Some(ui) = ui_t.upgrade() {
                        ui.set_instalando_libreoffice(false);
                        ui.set_libreoffice_listo(resultado);
                        if !resultado {
                            ui.set_libreoffice_error(SharedString::from(
                                "No se pudo descargar o instalar LibreOffice. Verifica tu conexión a internet o instálalo manualmente desde libreoffice.org"
                            ));
                        }
                    }
                });
            });
        });
                }

                ui.on_agregar_pdf(move || {
        let ui = ui_pdf.unwrap();
        if let Some(path) = rfd::FileDialog::new().add_filter("Presentaciones", &["pdf", "pptx", "ppt", "odp"]).pick_file() {
            let file_name  = path.file_name().unwrap_or_default().to_string_lossy().to_string();
            ui.set_is_importing_pdf(true);
            ui.set_pdf_import_progress(0.0);
            ui.set_pdf_import_filename(SharedString::from(&file_name));

            let ui_t       = ui_pdf.clone();
            let state_t    = Arc::clone(&state_pdf);
            let path_clone = path.clone();
            let udd_clone  = udd_pdf.clone();

            thread::spawn(move || {
                // Buscar libpdfium en múltiples rutas sin panic
                let exe_dir = std::env::current_exe()
                    .unwrap_or_default()
                    .parent()
                    .unwrap_or(std::path::Path::new("."))
                    .to_path_buf();

                let pdfium_paths = [
    exe_dir.join("../share/readyshow"),
    exe_dir,
    std::path::PathBuf::from("/usr/share/readyshow"),
    std::path::PathBuf::from("/usr/lib"),
    std::path::PathBuf::from("."),
];

                let bind = pdfium_paths.iter().find_map(|p| {
                    Pdfium::bind_to_library(
                        Pdfium::pdfium_platform_library_name_at_path(p)
                    ).ok()
                });

                let bind = match bind {
                    Some(b) => b,
                    None => {
                        eprintln!("ERROR: No se encontró libpdfium en ninguna ruta");
                        let ui_err = ui_t.clone();
                        let _ = slint::invoke_from_event_loop(move || {
                            if let Some(ui) = ui_err.upgrade() {
                                ui.set_is_importing_pdf(false);
                            }
                        });
                        return;
                    }
                };

                let pdfium = Pdfium::new(bind);

                // Si es PPTX/PPT/ODP, conviértelo a PDF primero con LibreOffice.
                // Si ya es PDF, se usa el archivo tal cual, sin pasos extra.
                let ext = path_clone.extension()
                    .and_then(|e| e.to_str())
                    .unwrap_or("")
                    .to_lowercase();
                let pdf_a_abrir: PathBuf = if ext == "pptx" || ext == "ppt" || ext == "odp" {
                    println!("📎 Detectada presentación ({}). Convirtiendo con LibreOffice...", ext);
                    match convertir_pptx_a_pdf(&path_clone, &udd_clone) {
                        Some(p) => {
                            println!("✅ Conversión exitosa: {:?}", p);
                            p
                        }
                        None => {
                            eprintln!("❌ ERROR: No se pudo convertir la presentación.");
                            let ui_err = ui_t.clone();
                            let _ = slint::invoke_from_event_loop(move || {
                                if let Some(ui) = ui_err.upgrade() {
                                    ui.set_is_importing_pdf(false);
                                }
                            });
                            return;
                        }
                    }
                } else {
                    path_clone.clone()
                };

                let document = match pdfium.load_pdf_from_file(&pdf_a_abrir, None) {
                    Ok(d) => d,
                    Err(e) => {
                        eprintln!("ERROR al abrir PDF: {}", e);
                        let ui_err = ui_t.clone();
                        let _ = slint::invoke_from_event_loop(move || {
                            if let Some(ui) = ui_err.upgrade() {
                                ui.set_is_importing_pdf(false);
                            }
                        });
                        return;
                    }
                };

                let total_pages = document.pages().len();
                let safe_name   = file_name.replace(' ', "_").replace(".pdf", "");

                let out_dir = udd_clone.join("pdfs").join(&safe_name);
                if let Err(e) = fs::create_dir_all(&out_dir) {
                    eprintln!("ERROR creando directorio {:?}: {}", out_dir, e);
                    let ui_err = ui_t.clone();
                    let _ = slint::invoke_from_event_loop(move || {
                        if let Some(ui) = ui_err.upgrade() {
                            ui.set_is_importing_pdf(false);
                        }
                    });
                    return;
                }

                // Pdfium renderiza en secuencia (no admite llamadas concurrentes sobre un
                // documento) y cada lote se codifica en paralelo. Procesar por lotes evita
                // tener todas las páginas sin comprimir en memoria a la vez.
                const PAGINAS_POR_LOTE: usize = 4;
                let mut saved_pages_paths: Vec<String> = Vec::with_capacity(total_pages as usize);
                let mut thumb_path_str = String::new();
                let mut lote: Vec<(usize, image::DynamicImage)> =
                    Vec::with_capacity(PAGINAS_POR_LOTE);
                let ultima = (total_pages as usize).saturating_sub(1);

                for (i, page) in document.pages().iter().enumerate() {
                    let config = PdfRenderConfig::new().set_target_width(resolucion_pdf());
                    match page.render_with_config(&config) {
                        Ok(bitmap) => lote.push((i, bitmap.as_image())),
                        Err(e) => eprintln!("ERROR renderizando página {}: {}", i, e),
                    }
                    if lote.len() < PAGINAS_POR_LOTE && i != ultima {
                        continue;
                    }

                    if let Some((_, primera)) = lote.iter().find(|(i, _)| *i == 0) {
                        let t_path = out_dir.join("thumb.jpg");
                        if primera.thumbnail(200, 200).save(&t_path).is_ok() {
                            thumb_path_str = t_path.to_string_lossy().to_string();
                        }
                    }
                    // `collect` conserva el orden de las páginas aunque terminen desordenadas.
                    let guardadas: Vec<Option<String>> = lote
                        .par_iter()
                        .map(|(i, img)| {
                            let page_path = out_dir.join(format!("page_{}.jpg", i));
                            match img.save(&page_path) {
                                Ok(()) => Some(page_path.to_string_lossy().to_string()),
                                Err(e) => {
                                    eprintln!("ERROR guardando página {}: {}", i, e);
                                    None
                                }
                            }
                        })
                        .collect();
                    saved_pages_paths.extend(guardadas.into_iter().flatten());
                    lote.clear();

                    let progress = (i as f32 + 1.0) / total_pages as f32;
                    let ui_prog = ui_t.clone();
                    let _ = slint::invoke_from_event_loop(move || {
                        if let Some(ui) = ui_prog.upgrade() {
                            ui.set_pdf_import_progress(progress);
                        }
                    });
                }

                state_t.write().unwrap().push(PdfData {
                    name:       file_name,
                    thumb_path: thumb_path_str,
                    pages:      saved_pages_paths,
                    ultima:     None,
                });

                let ui_fin    = ui_t.clone();
                let state_fin = Arc::clone(&state_t);
                let _ = slint::invoke_from_event_loop(move || {
                    if let Some(ui) = ui_fin.upgrade() {
                        ui.set_is_importing_pdf(false);
                        let items = state_fin.read().unwrap();
                        let slint_items: Vec<PdfItem> = items.iter().enumerate().map(|(i, item)| {
                            let img = slint::Image::load_from_path(
                                std::path::Path::new(&item.thumb_path)
                            ).unwrap_or_default();
                            PdfItem {
                                id:            i as i32,
                                nombre:        SharedString::from(&item.name),
                                miniatura:     img,
                                total_paginas: item.pages.len() as i32,
                            }
                        }).collect();
                        ui.set_pdf_items(ModelRc::from(Rc::new(VecModel::from(slint_items))));
                    }
                });
            });
        }
    });
            }
            {
                let ui_pdf_sel = ui.as_weak();
                let state_pdf_s = Arc::clone(&pdf_state);
                ui.on_seleccionar_pdf(move |idx| {
                    let ui = ui_pdf_sel.unwrap();
                    ui.set_selected_pdf_idx(idx);
                    let ultima = state_pdf_s
                        .read()
                        .unwrap()
                        .get(idx as usize)
                        .and_then(|pdf| pdf.ultima)
                        .map_or(-1, |pagina| pagina as i32);
                    ui.set_pdf_ultima_pagina(ultima);
                    ui.set_pdf_scroll_y(0.0);
                    ui.set_pdf_pages(ModelRc::from(Rc::new(VecModel::<slint::Image>::from(
                        vec![],
                    ))));

                    let ui_t = ui_pdf_sel.clone();
                    let state_t = Arc::clone(&state_pdf_s);
                    thread::spawn(move || {
                        let paths: Vec<String> = {
                            let state = state_t.read().unwrap();
                            match state.get(idx as usize) {
                                Some(pdf) => pdf.pages.clone(),
                                None => return,
                            }
                        };

                        // El panel solo necesita miniaturas; la página completa se abre
                        // al proyectarla. Una página ilegible ocupa su lugar en negro para
                        // no desplazar los índices.
                        let decoded: Vec<(u32, u32, Vec<u8>)> = paths
                            .par_iter()
                            .map(|p| match image::open(p) {
                                Ok(img) => {
                                    let img = img.thumbnail(640, 360).into_rgba8();
                                    (img.width(), img.height(), img.into_raw())
                                }
                                Err(_) => (1, 1, vec![0, 0, 0, 255]),
                            })
                            .collect();

                        let _ = slint::invoke_from_event_loop(move || {
                            if let Some(ui) = ui_t.upgrade() {
                                if ui.get_selected_pdf_idx() == idx {
                                    let pages_img: Vec<slint::Image> = decoded
                                        .into_iter()
                                        .map(|(w, h, raw)| {
                                            let mut buf =
                                                SharedPixelBuffer::<slint::Rgba8Pixel>::new(w, h);
                                            buf.make_mut_bytes().copy_from_slice(&raw);
                                            slint::Image::from_rgba8(buf)
                                        })
                                        .collect();
                                    ui.set_pdf_pages(ModelRc::from(Rc::new(VecModel::from(
                                        pages_img,
                                    ))));
                                    // Vuelve a la última página, y la proyecta si se pidió.
                                    ui.invoke_mostrar_pagina_pdf(ui.get_pdf_ultima_pagina());
                                    let pendiente = ui.get_pdf_proyectar_al_cargar();
                                    ui.set_pdf_proyectar_al_cargar(-1);
                                    if pendiente >= 0 {
                                        ui.invoke_proyectar_pdf_pagina(pendiente);
                                    }
                                }
                            }
                        });
                    });
                });
            }

            {
                let ui_pdf_proj = ui.as_weak();
                let p_pdf = proyector.as_weak();
                let vp_pdf = Arc::clone(&video_player);
                let vp_lib_pdf = Arc::clone(&biblioteca_video_player); // ← AÑADIR
                let bloqueo = Arc::clone(&bloqueo_estilos);
                let pdf_state_proj = Arc::clone(&pdf_state);
                let overlay_pdf = Arc::clone(&overlay_estado);
                let previa = Rc::clone(&previa);
                ui.on_proyectar_pdf_pagina(move |page_idx| {
                    let ui = ui_pdf_proj.unwrap();
                    let p = p_pdf.unwrap();
                    bloqueo.store(true, Ordering::Release);
                    ui.set_is_video_projecting(false);
                    ui.set_active_pdf_page(page_idx);
                    ui.set_pdf_en_vivo(ui.get_selected_pdf_idx());
                    ui.set_pdf_ultima_pagina(page_idx);
                    {
                        let mut pdfs = pdf_state_proj.write().unwrap();
                        if let Some(pdf) = pdfs.get_mut(ui.get_selected_pdf_idx() as usize) {
                            pdf.ultima = Some(page_idx as usize);
                        }
                        actualizar_atajos_pdf(&ui, &pdfs);
                    }
                    let current_pages = ui.get_pdf_pages();
                    if let Some(miniatura) = current_pages.row_data(page_idx as usize) {
                        let ruta_pagina = pdf_state_proj
                            .read()
                            .unwrap()
                            .get(ui.get_selected_pdf_idx() as usize)
                            .and_then(|pdf| pdf.pages.get(page_idx as usize).cloned());
                        let img = ruta_pagina
                            .as_deref()
                            .and_then(cargar_imagen_completa)
                            .unwrap_or_else(|| miniatura.clone());
                        detener_todo_video(&p, &vp_pdf, &vp_lib_pdf); // ← REEMPLAZA a "vp_pdf.lock().unwrap().detener();" + las 2 líneas de biblioteca_video_frame
                        p.set_es_video(false);
                        limpiar_texto_proyeccion(&p);
                        p.set_fondo_imagen_aspecto(slint::SharedString::from("contain"));
                        p.set_fondo_imagen(img);
                        p.set_mostrar_imagen(true);
                        p.set_fondo_opacity(0.0);
                        dejar_estrofa(&ui);
                        previa.mostrar_pagina(miniatura);

                        // ── Notificar a OBS ──
                        if ui.get_overlay_solo_texto() {
                            let mut e = overlay_pdf.lock().unwrap();
                            e.video_activo = false;
                            e.texto.clear();
                            e.referencia.clear();
                            e.fondo_tipo = "transparente".to_string();
                            e.fondo_color.clear();
                            e.fondo_opacity = 0.0;
                            e.fondo_imagen_bytes = Default::default();
                            e.fondo_version += 1;
                        } else {
                            if let Some(ruta_pagina) = ruta_pagina {
                                let mut e = overlay_pdf.lock().unwrap();
                                e.video_activo = false;
                                e.texto.clear();
                                e.referencia.clear();
                                e.fondo_tipo = "imagen".to_string();
                                e.fondo_opacity = 0.0;
                                e.fondo_ajuste = "contain".to_string();
                                e.usar_imagen(
                                    &ruta_pagina,
                                    content_type_desde_extension(&ruta_pagina),
                                );
                            }
                        }
                    }
                });
            }

            {
                let ui_atajo = ui.as_weak();
                let pdfs = Arc::clone(&pdf_state);
                ui.on_abrir_atajo_pdf(move |idx, proyectar| {
                    let ui = ui_atajo.unwrap();
                    let Some(pagina) = pdfs
                        .read()
                        .unwrap()
                        .get(idx as usize)
                        .and_then(|pdf| pdf.ultima)
                    else {
                        return;
                    };
                    let pagina = pagina as i32;
                    ui.set_active_tab(SharedString::from("pdf"));
                    if ui.get_selected_pdf_idx() == idx && ui.get_pdf_pages().row_count() > 0 {
                        ui.invoke_mostrar_pagina_pdf(pagina);
                        if proyectar {
                            ui.invoke_proyectar_pdf_pagina(pagina);
                        }
                    } else {
                        ui.set_pdf_proyectar_al_cargar(if proyectar { pagina } else { -1 });
                        ui.invoke_seleccionar_pdf(idx);
                    }
                });
                let ui_quitar = ui.as_weak();
                let pdfs = Arc::clone(&pdf_state);
                ui.on_quitar_atajo_pdf(move |idx| {
                    let ui = ui_quitar.unwrap();
                    let mut pdfs = pdfs.write().unwrap();
                    if let Some(pdf) = pdfs.get_mut(idx as usize) {
                        pdf.ultima = None;
                    }
                    if ui.get_selected_pdf_idx() == idx {
                        ui.set_pdf_ultima_pagina(-1);
                    }
                    actualizar_atajos_pdf(&ui, &pdfs);
                });
            }

            ui.on_eliminar_pdf(move |_idx| { /* Lógica de borrado local */ });

            {
                let multi_state = Arc::clone(&multimedia_state);
                let refresh_clone = refresh_multimedia.clone();
                let bsc_aspecto = build_and_save_config.clone();
                ui.on_cambiar_aspecto_multimedia(move |idx, aspecto| {
                    let mut state = multi_state.write().unwrap();
                    if let Some(item) = state.get_mut(idx as usize) {
                        item.aspecto = aspecto.to_string();
                    }
                    drop(state);
                    refresh_clone();
                    bsc_aspecto();
                });
            }

            {
                let multi_state = Arc::clone(&multimedia_state);
                let refresh_clone = refresh_multimedia.clone();
                let ui_handle = ui.as_weak();
                let bsc_del_multi = build_and_save_config.clone();
                ui.on_eliminar_multimedia(move |idx| {
                    let mut state = multi_state.write().unwrap();
                    if (idx as usize) < state.len() {
                        state.remove(idx as usize);
                    }
                    drop(state);
                    let ui = ui_handle.unwrap();
                    ui.set_selected_media_idx(-1);
                    refresh_clone();
                    bsc_del_multi();
                });
            }

            {
                let weak = ui.as_weak();
                let cache = Arc::clone(&image_cache_fondo);
                let media = Arc::clone(&multimedia_state);
                ui.on_cambiar_resolucion_preview_imagen(move |index| {
                    if let Some(ui) = weak.upgrade() {
                        ui.set_image_preview_resolution(index);
                        let path = media
                            .read()
                            .unwrap()
                            .get(ui.get_selected_media_idx() as usize)
                            .map(|item| item.path.clone());
                        if let Some(path) = path {
                            ui.set_selected_media_full_img(
                                load_image_preview_cached(
                                    &cache,
                                    &path,
                                    preview_resolution::height(index),
                                )
                                .unwrap_or_default(),
                            );
                        }
                    }
                });
                let weak = ui.as_weak();
                let player = Arc::clone(&preview_player);
                ui.on_cambiar_resolucion_preview_video(move |index| {
                    if let Some(ui) = weak.upgrade() {
                        ui.set_video_preview_resolution(index);
                        player
                            .lock()
                            .unwrap()
                            .set_preview_resolution(preview_resolution::height(index));
                    }
                });
            }

            {
                let ui_h = ui.as_weak();
                let multi_state = Arc::clone(&multimedia_state);
                let img_cache_fondo_sel = Arc::clone(&image_cache_fondo);
                ui.on_seleccionar_media_item(move |idx| {
                    let ui = ui_h.unwrap();
                    let path = {
                        let state = multi_state.read().unwrap();
                        state.get(idx as usize).map(|i| i.path.clone())
                    };
                    if let Some(p) = path {
                        if let Some(img_prev) = load_image_preview_cached(
                            &img_cache_fondo_sel,
                            &p,
                            preview_resolution::height(ui.get_image_preview_resolution()),
                        ) {
                            ui.set_selected_media_full_img(img_prev);
                        }
                    }
                });
            }

            {
                let p_handle = proyector.as_weak();
                let multi_state = Arc::clone(&multimedia_state);
                let vp = Arc::clone(&video_player);
                let vp_lib_mm = Arc::clone(&biblioteca_video_player); // ← AÑADIR
                let ui_h = ui.as_weak();
                let bloqueo = Arc::clone(&bloqueo_estilos);
                let image_cache_mm = Arc::clone(&image_cache);
                let refresh_multimedia_mm = refresh_multimedia.clone();
                let bsc_multi_mm = build_and_save_config.clone();
                let overlay_mm = Arc::clone(&overlay_estado);
                let previa = Rc::clone(&previa);
                ui.on_proyectar_multimedia(move |idx| {
                    let p = p_handle.unwrap();
                    let ui_local = ui_h.unwrap();
                    bloqueo.store(true, Ordering::Release);
                    ui_local.set_is_video_projecting(false);

                    let ruta = {
                        let state = multi_state.read().unwrap();
                        state.get(idx as usize).map(|item| item.path.clone())
                    };

                    let Some(ruta) = ruta else { return };

                    if !archivo_existe(&ruta) {
                        multi_state
                            .write()
                            .unwrap()
                            .retain(|item| item.path != ruta);
                        image_cache_mm.lock().unwrap().remove(&ruta);
                        ui_local.set_selected_media_idx(-1);
                        refresh_multimedia_mm();
                        bsc_multi_mm();
                        mostrar_aviso(
                            &ui_h,
                            "El archivo ya no existe y fue removido de la biblioteca.",
                        );
                        return;
                    }

                    if let Ok(img) = slint::Image::load_from_path(std::path::Path::new(&ruta)) {
                        dejar_pdf(&ui_local);
                        dejar_estrofa(&ui_local);
                        detener_todo_video(&p, &vp, &vp_lib_mm); // ← REEMPLAZA a "vp.lock().unwrap().detener();" y las 2 líneas de biblioteca_video_frame
                        p.set_es_video(false);
                        p.set_bg_color(slint::Color::from_rgb_u8(0, 0, 0));
                        limpiar_texto_proyeccion(&p);
                        p.set_fondo_opacity(0.0);
                        let aspecto = {
                            let state = multi_state.read().unwrap();
                            state
                                .iter()
                                .find(|i| i.path == ruta)
                                .map(|i| i.aspecto.clone())
                                .unwrap_or_default()
                        };
                        p.set_fondo_imagen_aspecto(slint::SharedString::from(&aspecto));
                        p.set_fondo_imagen(img);
                        p.set_mostrar_imagen(true);

                        let mut e = overlay_mm.lock().unwrap();
                        e.video_activo = false;
                        e.texto.clear();
                        e.referencia.clear();
                        e.fondo_tipo = "imagen".to_string();
                        e.fondo_opacity = 0.0;
                        e.fondo_ajuste = match aspecto.as_str() {
                            "rellenar" => "cover".to_string(),
                            "estirar" => "fill".to_string(),
                            _ => "contain".to_string(),
                        };
                        e.usar_imagen(&ruta, content_type_desde_extension(&ruta));
                        drop(e);
                        previa.en_vivo_otra_cosa();
                    }
                });
            }
            {
                let ui_h = ui.as_weak();
                let multi_state = Arc::clone(&multimedia_state);
                let refrescar = refresh_multimedia.clone();
                let guardar = build_and_save_config.clone();
                let udd = user_data_dir_cfg.clone();
                // Las descargas terminan en otro hilo; la biblioteca se actualiza en el de la ventana.
                let (tx, rx) = std::sync::mpsc::channel();
                let agregar: Rc<dyn Fn()> = Rc::new({
                    let ui_h = ui_h.clone();
                    move || {
                        while let Ok(resultado) = rx.try_recv() {
                            let ui = ui_h.unwrap();
                            ui.set_agregando_enlace(false);
                            let (ruta, nombre): (PathBuf, String) = match resultado {
                                Ok(imagen) => imagen,
                                Err(error) => {
                                    let error: String = error;
                                    mostrar_aviso(&ui_h, &error);
                                    continue;
                                }
                            };
                            let path = ruta.to_string_lossy().to_string();
                            let indice = {
                                let mut items = multi_state.write().unwrap();
                                match items.iter().position(|i| i.path == path) {
                                    Some(existente) => existente,
                                    None => {
                                        items.push(MediaData {
                                            path,
                                            name: nombre,
                                            aspecto: "centro".to_string(),
                                            is_loop: false,
                                        });
                                        items.len() - 1
                                    }
                                }
                            };
                            refrescar();
                            guardar();
                            ui.set_selected_media_idx(indice as i32);
                            ui.invoke_seleccionar_media_item(indice as i32);
                        }
                    }
                });
                RECIBIR_IMAGEN.set(Some(agregar));
                ui.on_agregar_imagen_url(move |enlace| {
                    ui_h.unwrap().set_agregando_enlace(true);
                    let (tx, udd, enlace) = (tx.clone(), udd.clone(), enlace.to_string());
                    thread::spawn(move || {
                        let _ = tx.send(imagen_web::agregar(&enlace, &udd));
                        let _ = slint::invoke_from_event_loop(|| ejecutar_pendiente(&RECIBIR_IMAGEN));
                    });
                });
            }
            // ── Vídeos proyectables ──────────────────────────────────────────────────
            let refresh_videos = {
                let ui_handle = ui.as_weak();
                let state_arc = Arc::clone(&video_state);
                let img_cache_rv = Arc::clone(&image_cache);
                move || {
                    let ui = ui_handle.unwrap();
                    let items = state_arc.read().unwrap();
                    let slint_items: Vec<MediaItem> = items
                        .iter()
                        .enumerate()
                        .map(|(i, item)| {
                            let img = img_cache_rv
                                .lock()
                                .unwrap()
                                .get(&item.path)
                                .cloned()
                                .unwrap_or_else(|| {
                                    let pixel_buffer =
                                        SharedPixelBuffer::<slint::Rgba8Pixel>::new(80, 45);
                                    slint::Image::from_rgba8(pixel_buffer)
                                });
                            MediaItem {
                                id: i as i32,
                                nombre: SharedString::from(&item.name),
                                path: SharedString::from(&item.path),
                                img,
                                aspecto: SharedString::from("rellenar"),
                                is_loop: item.is_loop,
                            }
                        })
                        .collect();
                    ui.set_video_items(ModelRc::from(Rc::new(VecModel::from(slint_items))));
                }
            };
            refresh_multimedia();
            refresh_videos();

            {
                let mut paths_init: Vec<String> = video_state
                    .read()
                    .unwrap()
                    .iter()
                    .map(|v| v.path.clone())
                    .collect();
                paths_init.extend(state.lock().unwrap().biblias_video_paths.clone());
                paths_init.extend(state.lock().unwrap().cantos_video_paths.clone());
                let udd_init = user_data_dir_cfg.clone();
                let tx_init = thumb_tx.clone();
                thread::spawn(move || {
                    for ruta in paths_init {
                        if let Some(dynimg) = obtener_o_crear_miniatura_video(&ruta, &udd_init, 160)
                        {
                            let rgba = dynimg.to_rgba8();
                            let (w, h) = (rgba.width(), rgba.height());
                            let raw = rgba.into_raw();
                            let _ = tx_init.send((ruta.clone(), w, h, raw));
                        }
                    }
                });
            }

            // ── Timer que recoge miniaturas de video del canal y actualiza la UI ──
            {
                let img_cache_poll = Arc::clone(&image_cache);
                let refresh_poll = refresh_videos.clone();
                let ui_gal_poll = ui.as_weak();
                let state_gal_poll = Arc::clone(&state);
                let thumb_timer = slint::Timer::default();
                thumb_timer.start(
                    slint::TimerMode::Repeated,
                    std::time::Duration::from_millis(300),
                    move || {
                        let mut hubo_actualizacion = false;
                        while let Ok((ruta, w, h, raw)) = thumb_rx.try_recv() {
                            let mut buf = SharedPixelBuffer::<slint::Rgba8Pixel>::new(w, h);
                            buf.make_mut_bytes().copy_from_slice(&raw);
                            img_cache_poll
                                .lock()
                                .unwrap()
                                .insert(ruta, slint::Image::from_rgba8(buf));
                            hubo_actualizacion = true;
                        }
                        if hubo_actualizacion {
                            refresh_poll();
                            if let Some(ui) = ui_gal_poll.upgrade() {
                                let (pb, pc) = {
                                    let st = state_gal_poll.lock().unwrap();
                                    (
                                        st.biblias_video_paths.clone(),
                                        st.cantos_video_paths.clone(),
                                    )
                                };
                                ui.set_biblias_video_gallery(ModelRc::from(Rc::new(
                                    VecModel::from(construir_video_gallery(&pb, &img_cache_poll)),
                                )));
                                ui.set_cantos_video_gallery(ModelRc::from(Rc::new(
                                    VecModel::from(construir_video_gallery(&pc, &img_cache_poll)),
                                )));
                            }
                        }
                    },
                );
                std::mem::forget(thumb_timer);
            }

            {
                let vid_state = Arc::clone(&video_state);
                let refresh_clone = refresh_videos.clone();
                let bsc_add_vid = build_and_save_config.clone();
                let udd_av = user_data_dir_cfg.clone();
                let tx_av = thumb_tx.clone();
                ui.on_agregar_video(move || {
                    if let Some(path) = rfd::FileDialog::new()
                        .add_filter("Videos", &["mp4", "mkv", "avi", "mov"])
                        .pick_file()
                    {
                        let file_name = path
                            .file_name()
                            .unwrap_or_default()
                            .to_string_lossy()
                            .to_string();
                        let path_str = path.to_string_lossy().to_string();
                        vid_state.write().unwrap().push(MediaData {
                            path: path_str.clone(),
                            name: file_name,
                            aspecto: "rellenar".to_string(),
                            is_loop: false,
                        });
                        refresh_clone();
                        bsc_add_vid();

                        // Genera la miniatura en un hilo aparte y la manda por el canal.
                        // Nada de slint::Image se toca aquí: solo bytes crudos (Send).
                        let udd_t = udd_av.clone();
                        let tx_t = tx_av.clone();
                        thread::spawn(move || {
                            if let Some(dynimg) =
                                obtener_o_crear_miniatura_video(&path_str, &udd_t, 160)
                            {
                                let rgba = dynimg.to_rgba8();
                                let (w, h) = (rgba.width(), rgba.height());
                                let raw = rgba.into_raw();
                                let _ = tx_t.send((path_str.clone(), w, h, raw));
                            }
                        });
                    }
                });
            }

            {
                let ui_h = ui.as_weak();
                let vid_state = Arc::clone(&video_state);
                let refrescar = refresh_videos.clone();
                let guardar = build_and_save_config.clone();
                let udd = user_data_dir_cfg.clone();
                let miniaturas = thumb_tx.clone();
                let (tx, rx) =
                    std::sync::mpsc::channel::<std::result::Result<(String, String), String>>();
                let agregar: Rc<dyn Fn()> = Rc::new({
                    let ui_h = ui_h.clone();
                    move || {
                        while let Ok(resultado) = rx.try_recv() {
                            let ui = ui_h.unwrap();
                            ui.set_agregando_enlace(false);
                            let (path, name) = match resultado {
                                Ok(video) => video,
                                Err(error) => {
                                    mostrar_aviso(&ui_h, &error);
                                    continue;
                                }
                            };
                            let indice = {
                                let mut items = vid_state.write().unwrap();
                                match items.iter().position(|i| i.path == path) {
                                    Some(existente) => existente,
                                    None => {
                                        items.push(MediaData {
                                            path,
                                            name,
                                            aspecto: "rellenar".to_string(),
                                            is_loop: false,
                                        });
                                        items.len() - 1
                                    }
                                }
                            };
                            refrescar();
                            guardar();
                            ui.invoke_seleccionar_video_lista(indice as i32);
                        }
                    }
                });
                RECIBIR_VIDEO.set(Some(agregar));
                ui.on_agregar_video_url(move |enlace| {
                    ui_h.unwrap().set_agregando_enlace(true);
                    let (tx, miniaturas) = (tx.clone(), miniaturas.clone());
                    let (udd, enlace) = (udd.clone(), enlace.to_string());
                    thread::spawn(move || {
                        let resultado = video_web::consultar(&enlace).map(|video| {
                            let ruta = video.enlace.direccion();
                            if let Some(imagen) = video
                                .miniatura
                                .and_then(|datos| image::load_from_memory(&datos).ok())
                            {
                                let imagen = image::DynamicImage::ImageRgb8(
                                    imagen.thumbnail(640, 640).into_rgb8(),
                                );
                                let _ = imagen.save(ruta_thumb_video(&ruta, &udd));
                                let rgba = imagen.thumbnail(160, 160).into_rgba8();
                                let _ = miniaturas.send((
                                    ruta.clone(),
                                    rgba.width(),
                                    rgba.height(),
                                    rgba.into_raw(),
                                ));
                            }
                            (ruta, video.titulo)
                        });
                        let _ = tx.send(resultado);
                        let _ = slint::invoke_from_event_loop(|| ejecutar_pendiente(&RECIBIR_VIDEO));
                    });
                });
            }

            {
                let vid_state = Arc::clone(&video_state);
                let refresh_clone = refresh_videos.clone();
                let ui_handle = ui.as_weak();
                let prev_del = Arc::clone(&preview_player);
                let bsc_del_vid = build_and_save_config.clone();
                ui.on_eliminar_video(move |idx| {
                    let mut state = vid_state.write().unwrap();
                    if (idx as usize) < state.len() {
                        state.remove(idx as usize);
                    }
                    drop(state);
                    let ui = ui_handle.unwrap();
                    ui.set_selected_video_idx(-1);
                    prev_del.lock().unwrap().detener();
                    refresh_clone();
                    bsc_del_vid();
                });
            }

            {
                let ui_handle = ui.as_weak();
                let prev_sel = Arc::clone(&preview_player);
                let vid_state = Arc::clone(&video_state);
                let udd_sel = user_data_dir_cfg.clone();
                ui.on_seleccionar_video_lista(move |idx| {
                    let ui = ui_handle.unwrap();
                    ui.set_selected_video_idx(idx);
                    prev_sel.lock().unwrap().detener();
                    ui.set_is_preview_playing(false);
                    // Los videos por enlace muestran su carátula.
                    let caratula = vid_state
                        .read()
                        .unwrap()
                        .get(idx as usize)
                        .filter(|v| video_web::es_enlace(&v.path))
                        .and_then(|v| {
                            let ruta = ruta_thumb_video(&v.path, &udd_sel);
                            cargar_imagen_completa(&ruta.to_string_lossy())
                        });
                    ui.set_preview_video_frame(caratula.unwrap_or_default());
                    ui.set_is_video_projecting(false);
                });
            }

            {
                let vid_state = Arc::clone(&video_state);
                let ui_handle = ui.as_weak();
                let prev_clone = Arc::clone(&preview_player);
                ui.on_toggle_preview_video(move |idx| {
                    let ui = ui_handle.unwrap();
                    let state = vid_state.read().unwrap();
                    if let Some(item) = state.get(idx as usize) {
                        if video_web::es_enlace(&item.path) {
                            mostrar_aviso(&ui_handle, "Los videos por enlace se ven al proyectarlos.");
                            return;
                        }
                        let mut player = prev_clone.lock().unwrap();
                        let is_playing = ui.get_is_preview_playing();
                        if !is_playing {
                            if player.pipeline.is_some() {
                                let playing = player.toggle_play_pause();
                                ui.set_is_preview_playing(playing);
                            } else {
                                player.reproducir_preview(
                                    &item.path,
                                    ui.as_weak(),
                                    preview_resolution::height(ui.get_video_preview_resolution()),
                                );
                                ui.set_is_preview_playing(true);
                            }
                        } else {
                            let playing = player.toggle_play_pause();
                            ui.set_is_preview_playing(playing);
                        }
                    }
                });
            }

            {
                let vid_state = Arc::clone(&video_state);
                let ui_handle = ui.as_weak();
                let prev_clone = Arc::clone(&preview_player);
                ui.on_seek_preview_relativo(move |delta_secs| {
                    let ui = ui_handle.unwrap();
                    let idx = ui.get_selected_video_idx();
                    if idx < 0 {
                        return;
                    }
                    let mut player = prev_clone.lock().unwrap();
                    if player.pipeline.is_none() {
                        let state = vid_state.read().unwrap();
                        if let Some(item) = state
                            .get(idx as usize)
                            .filter(|v| !video_web::es_enlace(&v.path))
                        {
                            player.reproducir_preview(
                                &item.path,
                                ui.as_weak(),
                                preview_resolution::height(ui.get_video_preview_resolution()),
                            );
                            ui.set_is_preview_playing(true);
                        }
                    }
                    player.seek_relativo(delta_secs as f64);
                });
            }

            {
                let p_handle = proyector.as_weak();
                let vid_state = Arc::clone(&video_state);
                let vp_lib = Arc::clone(&biblioteca_video_player);
                let vp_fondo_v = Arc::clone(&video_player); // ← AÑADIR
                let ui_h = ui.as_weak();
                let bloqueo = Arc::clone(&bloqueo_estilos);
                let bsc_video_vv = build_and_save_config.clone();
                let overlay_vid = Arc::clone(&overlay_estado);
                let previa = Rc::clone(&previa);
                let udd_web = user_data_dir_cfg.clone();
                let pantalla_web = Arc::clone(&segunda_pantalla);
                ui.on_proyectar_video(move |idx| {
                    let p = p_handle.unwrap();
                    let ui = ui_h.unwrap();
                    bloqueo.store(true, Ordering::Release);

                    let item_info = {
                        let state = vid_state.read().unwrap();
                        state.get(idx as usize).map(|i| (i.path.clone(), i.is_loop))
                    };
                    let Some((ruta, is_loop)) = item_info else {
                        return;
                    };

                    if video_web::es_enlace(&ruta) {
                        let Some(enlace) = video_web::analizar(&ruta) else {
                            mostrar_aviso(&ui_h, "Ese enlace no se puede reproducir.");
                            return;
                        };
                        // El reproductor necesita la pantalla abierta; se abre sola si hay proyector.
                        if !p.window().is_visible() {
                            const FALTA: &str = "Abre primero la pantalla con el botón LIVE.";
                            if pantalla_web.lock().unwrap().is_none() {
                                mostrar_aviso(&ui_h, FALTA);
                                return;
                            }
                            ui.invoke_abrir_proyector();
                            let (ui_h, p_handle) = (ui_h.clone(), p_handle.clone());
                            slint::Timer::single_shot(
                                std::time::Duration::from_millis(1200),
                                move || {
                                    if p_handle.unwrap().window().is_visible() {
                                        ui_h.unwrap().invoke_proyectar_video(idx);
                                    } else {
                                        mostrar_aviso(&ui_h, FALTA);
                                    }
                                },
                            );
                            return;
                        }
                        detener_todo_video(&p, &vp_fondo_v, &vp_lib);
                        p.set_mostrar_video_biblioteca(true);
                        dejar_pdf(&ui);
                        dejar_estrofa(&ui);
                        {
                            // El reproductor del sitio no se puede enviar a OBS.
                            let mut e = overlay_vid.lock().unwrap();
                            e.video_activo = false;
                            e.texto.clear();
                            e.referencia.clear();
                        }
                        previa.en_vivo_otra_cosa();
                        match video_web::reproducir(
                            p.window(),
                            &udd_web,
                            &enlace,
                            is_loop,
                            ui.get_is_proyector_muted(),
                        ) {
                            Ok(()) => {
                                p.set_encima(!video_web::en_otra_ventana());
                                ui.set_proyector_progress(0.0);
                                ui.set_proyector_time(SharedString::from("00:00 / 00:00"));
                                ui.set_is_video_projecting(true);
                                ui.set_is_proyector_playing(true);
                            }
                            Err(error) => {
                                ui.set_is_video_projecting(false);
                                mostrar_aviso(&ui_h, &error);
                            }
                        }
                        return;
                    }

                    if !archivo_existe(&ruta) {
                        vid_state.write().unwrap().retain(|item| item.path != ruta);

                        // Reconstruye la lista visible sin depender de refresh_videos
                        // (evita problemas de orden de declaración en el archivo).
                        let items = vid_state.read().unwrap();
                        let slint_items: Vec<MediaItem> = items
                            .iter()
                            .enumerate()
                            .map(|(i, item)| {
                                let pixel_buffer =
                                    SharedPixelBuffer::<slint::Rgba8Pixel>::new(80, 45);
                                MediaItem {
                                    id: i as i32,
                                    nombre: SharedString::from(&item.name),
                                    path: SharedString::from(&item.path),
                                    img: slint::Image::from_rgba8(pixel_buffer),
                                    aspecto: SharedString::from("rellenar"),
                                    is_loop: item.is_loop,
                                }
                            })
                            .collect();
                        drop(items);
                        ui.set_video_items(ModelRc::from(Rc::new(VecModel::from(slint_items))));

                        ui.set_selected_video_idx(-1);
                        bsc_video_vv();
                        mostrar_aviso(
                            &ui_h,
                            "El video ya no existe y fue removido de la biblioteca.",
                        );
                        return;
                    }

                    // NOTA: no tocamos p.set_es_video / p.set_bg_color / p.set_fondo_imagen / etc.
                    // Esas propiedades siguen describiendo el FONDO de biblias/cantos intacto.
                    vp_fondo_v.lock().unwrap().detener();
                    detener_video_web(&p);
                    dejar_pdf(&ui);
                    dejar_estrofa(&ui);
                    previa.en_vivo_otra_cosa();
                    p.set_mostrar_video_biblioteca(true);
                    vp_lib
                        .lock()
                        .unwrap()
                        .reproducir(&ruta, p.as_weak(), is_loop, true);
                    vp_lib.lock().unwrap().set_mute(ui.get_is_proyector_muted());
                    ui.set_is_video_projecting(true);
                    ui.set_is_proyector_playing(true);

                    // ── AGREGAR: Notificar a OBS (video con audio) ──
                    // Servimos el archivo tal cual con soporte de Range; el
                    // <video> del navegador de OBS lo descarga y decodifica solo.
                    {
                        let mut e = overlay_vid.lock().unwrap();
                        e.video_activo = true;
                        e.video_ruta = ruta.clone();
                        e.video_loop = is_loop;
                        e.video_pausado = false;
                        e.video_silenciado = ui.get_is_proyector_muted();
                        e.video_posicion = 0.0;
                        e.video_token += 1;
                    }
                });
            }

            {
                let vp_controls = Arc::clone(&biblioteca_video_player);
                let ui_h = ui.as_weak();
                let overlay = Arc::clone(&overlay_estado);
                ui.on_toggle_proyector_play(move || {
                    let ui = ui_h.unwrap();
                    let is_playing = if video_web::activo() {
                        video_web::alternar()
                    } else {
                        vp_controls.lock().unwrap().toggle_play_pause()
                    };
                    ui.set_is_proyector_playing(is_playing);
                    overlay.lock().unwrap().video_pausado = !is_playing;
                });
            }

            {
                let vp_mute = Arc::clone(&biblioteca_video_player);
                let ui_h = ui.as_weak();
                let overlay = Arc::clone(&overlay_estado);
                ui.on_toggle_proyector_mute(move || {
                    let ui = ui_h.unwrap();
                    let new_mute = !ui.get_is_proyector_muted();
                    vp_mute.lock().unwrap().set_mute(new_mute);
                    video_web::silenciar(new_mute);
                    ui.set_is_proyector_muted(new_mute);
                    overlay.lock().unwrap().video_silenciado = new_mute;
                });
            }

            {
                let vp_seek = Arc::clone(&biblioteca_video_player);
                let overlay = Arc::clone(&overlay_estado);
                ui.on_seek_proyector_video(move |percent| {
                    if video_web::activo() {
                        video_web::ir(percent);
                        return;
                    }
                    let player = vp_seek.lock().unwrap();
                    let (_, duration) = player.get_position_and_duration();
                    player.seek_percentage(percent);
                    overlay.lock().unwrap().video_posicion =
                        duration as f64 * f64::from(percent) / 1000.0;
                });
            }

            // Evitar que el proyector sea minimizado (Win+D, Super+H, etc.)
            // Impedir que el proyector sea minimizado por atajos de teclado (Super+H, Win+D, etc.)
            // Anti-minimize: 100ms es lo suficientemente rápido para ser imperceptible
            let p_restore = proyector.as_weak();
            let pa_timer = Arc::clone(&proyector_abierto);
            let _restore_timer = slint::Timer::default();
            _restore_timer.start(
                slint::TimerMode::Repeated,
                std::time::Duration::from_millis(350), // antes 100ms — 3.5x menos wakeups
                move || {
                    if pa_timer.load(Ordering::Acquire) {
                        if let Some(p) = p_restore.upgrade() {
                            p.window().set_minimized(false);
                        }
                    }
                },
            );
            std::mem::forget(_restore_timer);

            let vp_timer = Arc::clone(&biblioteca_video_player);
            let ui_timer_handle = ui.as_weak();
            let p_timer = proyector.as_weak();
            let overlay_timer = Arc::clone(&overlay_estado);
            let _video_timer = slint::Timer::default();
            _video_timer.start(
                slint::TimerMode::Repeated,
                std::time::Duration::from_millis(750),
                move || {
                    if let Some(ui) = ui_timer_handle.upgrade() {
                        if ui.get_is_video_projecting() {
                            let web = video_web::estado();
                            let en_web = web.is_some();
                            let (pos_ms, dur_ms, playing) = if let Some(web) = web {
                                if let Some(error) = web.error {
                                    if let Some(p) = p_timer.upgrade() {
                                        detener_video_web(&p);
                                    }
                                    ui.set_is_video_projecting(false);
                                    mostrar_aviso(
                                        &ui_timer_handle,
                                        video_web::explicar_error(&error),
                                    );
                                    return;
                                }
                                ui.set_is_proyector_playing(web.sonando);
                                (
                                    (web.posicion * 1000.0) as u64,
                                    (web.duracion * 1000.0) as u64,
                                    web.sonando,
                                )
                            } else {
                                let player = vp_timer.lock().unwrap();
                                let (pos_ms, dur_ms) = player.get_position_and_duration();
                                let playing = player.pipeline.as_ref().is_some_and(|pipeline| {
                                    pipeline.current_state() == gst::State::Playing
                                });
                                (pos_ms, dur_ms, playing)
                            };
                            if !en_web {
                                let mut overlay = overlay_timer.lock().unwrap();
                                overlay.video_posicion = pos_ms as f64 / 1000.0;
                                overlay.video_pausado = !playing;
                            }
                            if dur_ms > 0 {
                                let progress = pos_ms as f32 / dur_ms as f32;
                                ui.set_proyector_progress(progress);
                                let pos_sec = pos_ms / 1000;
                                let dur_sec = dur_ms / 1000;
                                let time_str = format!(
                                    "{:02}:{:02} / {:02}:{:02}",
                                    pos_sec / 60,
                                    pos_sec % 60,
                                    dur_sec / 60,
                                    dur_sec % 60
                                );
                                ui.set_proyector_time(slint::SharedString::from(time_str));
                            }
                        }
                    }
                },
            );
            std::mem::forget(_video_timer);

            {
                let vid_state_mode = Arc::clone(&video_state);
                let refresh_clone = refresh_videos.clone();
                let bsc_modo = build_and_save_config.clone();
                ui.on_cambiar_modo_reproduccion(move |idx, modo| {
                    let mut state = vid_state_mode.write().unwrap();
                    if let Some(item) = state.get_mut(idx as usize) {
                        item.is_loop = modo == "bucle";
                    }
                    drop(state);
                    refresh_clone();
                    bsc_modo();
                });
            }

            // ── Favoritos — cantos ───────────────────────────────────────────────────
            {
                let ui_h = ui.as_weak();
                let state = Arc::clone(&state);
                let c_clone = cargar_cantos.clone();
                ui.on_toggle_favorito_canto(move |id| {
                    let ui = ui_h.unwrap();
                    let favs = {
                        let estado = state.lock().unwrap();
                        estado.toggle_favorito_canto(id, &estado.get_canto_titulo(id));
                        estado.get_all_favoritos()
                    };
                    actualizar_favoritos(&ui, favs);
                    c_clone(ui.get_buscador_texto().to_string());
                });
            }

            // ── Favoritos — versículos ───────────────────────────────────────────────
            {
                let ui_h = ui.as_weak();
                let state = Arc::clone(&state);
                let cb_lib = Arc::clone(&current_biblia_libro);
                let cb_cap = Arc::clone(&current_biblia_capitulo);
                ui.on_toggle_favorito_estrofa(move |referencia, texto| {
                    // Solo se guardan versículos ("Libro cap:vers"); una estrofa de canto
                    // terminaría en favoritos de Biblia con una referencia inválida.
                    if !RE_FAV.is_match(&referencia) {
                        return;
                    }
                    let ui = ui_h.unwrap();
                    {
                        state
                            .lock()
                            .unwrap()
                            .toggle_favorito_versiculo(&referencia, &texto);
                    }
                    let lib = *cb_lib.lock().unwrap();
                    let cap = *cb_cap.lock().unwrap();
                    let (versiculos, fav_refs, favs, titulo_cap) = {
                        let mut estado = state.lock().unwrap();
                        let book_name = ui.get_selected_bible_book().nombre.to_string();
                        let t = format!("{} {}", book_name, cap);
                        let vs = if lib != -1 && cap != -1 {
                            estado.get_capitulo(lib, cap)
                        } else {
                            Vec::new()
                        };
                        let fr = estado.get_favoritos_refs_versiculos_actual();
                        let fa = estado.get_all_favoritos();
                        (vs, fr, fa, t)
                    };
                    if !versiculos.is_empty() {
                        let diapos: Vec<DiapositivaUI> = versiculos
                            .iter()
                            .map(|v| versiculo_a_ui_fav(v, &fav_refs, &titulo_cap))
                            .collect();
                        ui.set_estrofas_actuales(ModelRc::from(Rc::new(VecModel::from(diapos))));
                    }
                    actualizar_favoritos(&ui, favs);
                });
            }

            // ── Eliminar favorito ───────────────────────────────────────────────────
            {
                let ui_h = ui.as_weak();
                let state = Arc::clone(&state);
                let c_clone = cargar_cantos.clone();
                let cb_lib = Arc::clone(&current_biblia_libro);
                let cb_cap = Arc::clone(&current_biblia_capitulo);
                ui.on_eliminar_favorito(move |fav| {
                    let ui = ui_h.unwrap();
                    let (favs, versiculos, fav_refs, titulo_cap) = {
                        let mut estado = state.lock().unwrap();
                        estado.eliminar_favorito_item(
                            fav.id,
                            fav.tipo.as_str(),
                            fav.referencia.as_str(),
                            fav.version.as_str(),
                        );
                        let fa = estado.get_all_favoritos();
                        let fr = estado.get_favoritos_refs_versiculos_actual();
                        let lib = *cb_lib.lock().unwrap();
                        let cap = *cb_cap.lock().unwrap();
                        let book_name = ui.get_selected_bible_book().nombre.to_string();
                        let t = format!("{} {}", book_name, cap);
                        let vs = if lib != -1 && cap != -1 {
                            estado.get_capitulo(lib, cap)
                        } else {
                            Vec::new()
                        };
                        (fa, vs, fr, t)
                    };
                    actualizar_favoritos(&ui, favs);
                    c_clone(ui.get_buscador_texto().to_string());
                    if !versiculos.is_empty() {
                        let diapos: Vec<DiapositivaUI> = versiculos
                            .iter()
                            .map(|v| versiculo_a_ui_fav(v, &fav_refs, &titulo_cap))
                            .collect();
                        ui.set_estrofas_actuales(ModelRc::from(Rc::new(VecModel::from(diapos))));
                    }
                });
            }

            // ── Abrir favorito ───────────────────────────────────────────────────────
            {
                let ui_h = ui.as_weak();
                let state = Arc::clone(&state);
                let cb_lib = Arc::clone(&current_biblia_libro);
                let cb_cap = Arc::clone(&current_biblia_capitulo);
                ui.on_abrir_favorito(move |fav, solo_previsualizar| {
                    let ui = ui_h.unwrap();
                    if fav.tipo == "canto" {
                        *cb_lib.lock().unwrap() = -1;
                        *cb_cap.lock().unwrap() = -1;
                        ui.set_active_tab(SharedString::from("cantos"));
                        ui.set_scroll_to_y(0.0);
                        let id = fav.id;
                        let state_t = Arc::clone(&state);
                        let ui_t = ui.as_weak();
                        let fav_titulo = fav.titulo.to_string();
                        thread::spawn(move || {
                            let (titulo, diapos_db) = {
                                let estado = state_t.lock().unwrap();
                                let mut diapos = estado.get_canto_diapositivas(id);
                                let mut tit = estado.get_canto_titulo(id);
                                if diapos.is_empty() && !fav_titulo.is_empty() {
                                    if let Ok(canto_id) = estado.cantos_db.query_row(
                                        "SELECT id FROM cantos WHERE titulo = ? LIMIT 1",
                                        [&fav_titulo],
                                        |r| r.get::<_, i32>(0),
                                    ) {
                                        diapos = estado.get_canto_diapositivas(canto_id);
                                        tit = estado.get_canto_titulo(canto_id);
                                    }
                                }
                                if tit.is_empty() && !fav_titulo.is_empty() {
                                    tit = fav_titulo;
                                }
                                (tit, diapos)
                            };
                            let diapos: Vec<DiapositivaUI> =
                                diapos_db.iter().map(diapositiva_a_ui).collect();
                            let _ = slint::invoke_from_event_loop(move || {
                                if let Some(ui) = ui_t.upgrade() {
                                    ui.set_elemento_seleccionado(SharedString::from(&titulo));
                                    ui.set_scroll_to_y(0.0);
                                    ui.set_estrofas_actuales(ModelRc::from(Rc::new(
                                        VecModel::from(diapos),
                                    )));
                                    ui.set_active_estrofa_index(-1);
                                    ui.set_preview_estrofa_index(-1);
                                    ui.set_scroll_to_y(0.0);
                                    ui.invoke_focus_panel();
                                }
                            });
                        });
                    } else {
                        ui.set_active_tab(SharedString::from("biblias"));
                        let ref_str = fav.referencia.to_string();
                        let fav_version_str = fav.version.to_string();
                        let fav_version_id = fav.id;
                        // OPT-1: RE_FAV compilada una sola vez
                        if let Some(caps) = RE_FAV.captures(&ref_str) {
                            let libro_nombre = caps[1].to_string();
                            let capitulo: i32 = caps[2].parse().unwrap_or(1);
                            let versiculo_num: i32 = caps[3].parse().unwrap_or(1);
                            if let Some((libro_id, nombre_real)) =
                                buscar_libro_inteligente(&libro_nombre)
                            {
                                *cb_lib.lock().unwrap() = libro_id;
                                *cb_cap.lock().unwrap() = capitulo;
                                let titulo = format!("{} {}", nombre_real, capitulo);
                                ui.set_elemento_seleccionado(SharedString::from(&titulo));
                                ui.set_selected_bible_book(BookInfo {
                                    id: libro_id,
                                    nombre: SharedString::from(&nombre_real),
                                    capitulos: 0,
                                });
                                let state_t = Arc::clone(&state);
                                let ui_t = ui.as_weak();
                                thread::spawn(move || {
                                    let (versiculos, fav_refs, nombre_version_completo) = {
                                        let mut estado = state_t.lock().unwrap();

                                        let matched_version = if fav_version_id > 0 {
                                            estado
                                                .versiones
                                                .iter()
                                                .find(|v| v.id == fav_version_id)
                                                .cloned()
                                        } else {
                                            None
                                        }
                                        .or_else(|| {
                                            if !fav_version_str.is_empty() {
                                                estado
                                                    .versiones
                                                    .iter()
                                                    .find(|v| {
                                                        v.sigla
                                                            .eq_ignore_ascii_case(&fav_version_str)
                                                            || v.nombre_completo
                                                                .eq_ignore_ascii_case(
                                                                    &fav_version_str,
                                                                )
                                                    })
                                                    .cloned()
                                            } else {
                                                None
                                            }
                                        });

                                        if let Some(v_info) = &matched_version {
                                            estado.current_version_id = v_info.id;
                                        }

                                        let ver_name = matched_version
                                            .map(|v| v.nombre_completo)
                                            .unwrap_or_default();
                                        let vs = estado.get_capitulo(libro_id, capitulo);
                                        let fr = estado.get_favoritos_refs_versiculos_actual();
                                        (vs, fr, ver_name)
                                    };
                                    let _ = slint::invoke_from_event_loop(move || {
                                        let ui = ui_t.unwrap();
                                        if !nombre_version_completo.is_empty() {
                                            ui.set_current_bible_version(SharedString::from(
                                                &nombre_version_completo,
                                            ));
                                        }
                                        let mut target_idx = 0i32;
                                        let diapos: Vec<DiapositivaUI> = versiculos
                                            .iter()
                                            .enumerate()
                                            .map(|(i, v)| {
                                                if v.versiculo == versiculo_num {
                                                    target_idx = i as i32;
                                                }
                                                versiculo_a_ui_fav(v, &fav_refs, &titulo)
                                            })
                                            .collect();
                                        ui.set_estrofas_actuales(ModelRc::from(Rc::new(
                                            VecModel::from(diapos.clone()),
                                        )));
                                        // En rojo solo lo que se proyecta; la vista previa va en azul.
                                        if solo_previsualizar {
                                            ui.set_active_estrofa_index(-1);
                                            ui.set_preview_estrofa_index(target_idx);
                                            if let Some(d) = diapos.get(target_idx as usize) {
                                                ui.invoke_previsualizar_estrofa(
                                                    d.texto.clone(),
                                                    SharedString::from(format!(
                                                        "{}:{}",
                                                        titulo, d.orden
                                                    )),
                                                );
                                            }
                                        } else {
                                            ui.set_active_estrofa_index(target_idx);
                                            ui.set_preview_estrofa_index(-1);
                                        }
                                        ui.invoke_mostrar_versiculo(target_idx);
                                        if !solo_previsualizar
                                            && (target_idx as usize) < diapos.len()
                                        {
                                            let text = diapos[target_idx as usize].texto.clone();
                                            let ord = diapos[target_idx as usize].orden.clone();
                                            ui.invoke_proyectar_estrofa(
                                                text,
                                                SharedString::from(format!("{}:{}", titulo, ord)),
                                            );
                                        }
                                        ui.invoke_focus_panel();
                                    });
                                });
                            }
                        }
                    }
                });
            }

            {
                let p_close = proyector.as_weak();
                ui.window().on_close_requested(move || {
                    if let Some(p) = p_close.upgrade() {
                        detener_video_web(&p);
                        p.hide().unwrap();
                    }
                    slint::CloseRequestResponse::HideWindow
                });
            }

            remote_control::install(
                &ui,
                &proyector,
                Arc::clone(&state),
                Arc::clone(&overlay_estado),
                Arc::clone(&segunda_pantalla),
                Arc::clone(&current_biblia_libro),
                Arc::clone(&current_biblia_capitulo),
            );

            // ── Auto-proyección en segunda pantalla al iniciar ───────────────────────
            // Se dispara DESPUÉS de registrar todos los callbacks (incluido
            // on_abrir_proyector), reutilizando exactamente la misma lógica que usa
            // el botón LIVE — mismo código, mismo comportamiento en Windows y Linux.
            if cfg.auto_proyectar_inicio && segunda_pantalla.lock().unwrap().is_some() {
                let ui_auto = ui.as_weak();
                let timer_auto = slint::Timer::default();
                timer_auto.start(
                    slint::TimerMode::SingleShot,
                    std::time::Duration::from_millis(300),
                    move || {
                        if let Some(ui) = ui_auto.upgrade() {
                            ui.invoke_abrir_proyector();
                        }
                    },
                );
                std::mem::forget(timer_auto);
            }
            if ui.get_overlay_auto_inicio() {
                ui.invoke_abrir_modal_overlay();
                ui.invoke_toggle_servidor_overlay();
                if !ui.get_overlay_servidor_activo() {
                    mostrar_aviso(&ui.as_weak(), "OBS: no se pudo iniciar el servidor");
                }
            }
            // Primero mostramos la ventana principal ya creada
            ui.window().show().unwrap();

            // Let the first frame render before releasing startup scratch space.
            slint::Timer::single_shot(
                std::time::Duration::from_secs(3),
                memory_policy::release_unused_heap,
            );

            // Inmediatamente después ocultamos el splash (cero espacios vacíos ni parpadeos)
            if let Some(s) = splash_handle_clon.upgrade() {
                let _ = s.window().hide();
            }

            // ==========================================================
            // --- ¡NUEVO! EVITAR QUE RUST DESTRUYA LAS VENTANAS ---
            // Mantenemos vivas las referencias fuertes de las ventanas
            // para que los botones (como el de Live) las encuentren al hacer clic.
            // ==========================================================
            std::mem::forget(proyector);
            std::mem::forget(medidor_win);
            std::mem::forget(ui);
        }); // <- Aquí termina el bloque invoke_from_event_loop
    }); // <- Aquí termina el hilo secundario

    // --- 5. BUCLE DE EVENTOS GLOBAL ---
    // Mantiene la aplicación corriendo de forma continua sin reiniciar ciclos de ventanas
    slint::run_event_loop()?;

    Ok(())
}
#[cfg(test)]
mod performance_regression_tests {
    use super::*;

    #[test]
    fn frame_brightness_preserves_threshold_and_formats() {
        for brightness in [0, 14, 15, 128, 255] {
            let rgba = image::DynamicImage::ImageRgba8(image::RgbaImage::from_pixel(
                3,
                2,
                image::Rgba([brightness, brightness, brightness, 255]),
            ));
            let rgb = image::DynamicImage::ImageRgb8(rgba.to_rgb8());
            let gray = image::DynamicImage::ImageLuma8(rgba.to_luma8());
            for frame in [rgba, rgb, gray] {
                assert_eq!(es_frame_casi_negro(&frame), brightness < 15);
            }
        }
    }

    #[test]
    fn stopping_player_releases_idle_bus_thread() {
        gst::init().unwrap();
        for flushing in [false, true] {
            let pipeline = gst::Pipeline::new();
            let bus = pipeline.bus().unwrap();
            bus.set_flushing(flushing);
            let (ready_tx, ready_rx) = std::sync::mpsc::channel();
            let (done_tx, done_rx) = std::sync::mpsc::channel();
            let mut player = NativeVideoPlayer::new();
            player.pipeline = Some(pipeline.upcast());
            let generacion = Arc::clone(&player.generacion);
            let mi_generacion = generacion.load(Ordering::Acquire);
            player.bus_thread = Some(thread::spawn(move || {
                ready_tx.send(()).unwrap();
                while siguiente_mensaje_pipeline(&bus, &generacion, mi_generacion).is_some() {}
                done_tx.send(()).unwrap();
            }));
            ready_rx.recv().unwrap();
            // Ejecutar detener fuera del hilo de prueba para detectar bloqueos.
            let stop_thread = thread::spawn(move || {
                player.detener();
                assert!(player.pipeline.is_none());
                assert!(player.bus_thread.is_none());
                player.detener();
            });
            done_rx
                .recv_timeout(std::time::Duration::from_secs(5))
                .unwrap();
            stop_thread.join().unwrap();
        }
    }
}

#[cfg(test)]
mod preview_resolution_tests {
    use super::*;

    #[test]
    fn changing_resolution_refreshes_paused_video_without_resuming() {
        gst::init().unwrap();
        let pipeline = gst::parse::launch(
            "videotestsrc ! video/x-raw,width=1280,height=720,pixel-aspect-ratio=1/1 ! videoconvert ! videoscale ! capsfilter name=resolution ! appsink name=frames max-buffers=1 drop=true",
        ).unwrap().downcast::<gst::Pipeline>().unwrap();
        let filter = pipeline.by_name("resolution").unwrap();
        filter.set_property("caps", preview_resolution::video_caps(480));
        let sink = pipeline
            .by_name("frames")
            .unwrap()
            .downcast::<gst_app::AppSink>()
            .unwrap();
        let mut player = NativeVideoPlayer::new();
        player.pipeline = Some(pipeline.clone().upcast());
        player.preview_capsfilter = Some(filter);
        pipeline.set_state(gst::State::Paused).unwrap();
        let sample = sink
            .try_pull_preroll(gst::ClockTime::from_seconds(5))
            .unwrap();
        assert_eq!(
            gst_video::VideoInfo::from_caps(sample.caps().unwrap())
                .unwrap()
                .height(),
            480
        );
        player.set_preview_resolution(240);
        let sample = sink
            .try_pull_preroll(gst::ClockTime::from_seconds(5))
            .unwrap();
        assert_eq!(
            gst_video::VideoInfo::from_caps(sample.caps().unwrap())
                .unwrap()
                .height(),
            240
        );
        assert_eq!(
            pipeline.state(gst::ClockTime::from_seconds(5)).1,
            gst::State::Paused
        );
        let pixels = preview_pixel_buffer(&sample, &mut None).unwrap();
        assert_eq!(pixels.height(), 240);
        player.detener();
    }
}

#[cfg(test)]
mod theme_tests {
    use super::*;

    #[test]
    fn legacy_configuration_preserves_light_and_dark_themes() {
        for oscuro in [false, true] {
            let mut config = serde_json::to_value(ConfigApp::default()).unwrap();
            config.as_object_mut().unwrap().remove("tema");
            config["tema_oscuro"] = oscuro.into();
            let loaded: ConfigApp = serde_json::from_value(config).unwrap();
            assert_eq!(loaded.tema, None);
            assert_eq!(
                TemaInterfaz::desde_flags(loaded.tema_oscuro, false),
                if oscuro {
                    TemaInterfaz::AzulOscuro
                } else {
                    TemaInterfaz::Blanco
                }
            );
        }
    }

    #[test]
    fn all_three_themes_survive_configuration_roundtrip() {
        for tema in [
            TemaInterfaz::Blanco,
            TemaInterfaz::AzulOscuro,
            TemaInterfaz::Negro,
        ] {
            let config = ConfigApp {
                tema: Some(tema),
                tema_oscuro: tema != TemaInterfaz::Blanco,
                ..ConfigApp::default()
            };
            let loaded: ConfigApp =
                serde_json::from_str(&serde_json::to_string(&config).unwrap()).unwrap();
            assert_eq!(loaded.tema, Some(tema));
            assert_eq!(
                TemaInterfaz::desde_flags(loaded.tema_oscuro, tema == TemaInterfaz::Negro),
                tema
            );
        }
    }
}

#[cfg(test)]
mod memory_integration_tests {
    use super::*;

    #[test]
    fn bounded_gallery_loading_preserves_slots_for_missing_files() {
        let directory = tempfile::tempdir().unwrap();
        let first = directory.path().join("first.png");
        let last = directory.path().join("last.png");
        image::RgbaImage::new(640, 360).save(&first).unwrap();
        image::RgbaImage::new(320, 180).save(&last).unwrap();
        let paths = vec![
            first.to_str().unwrap().into(),
            directory
                .path()
                .join("missing.png")
                .to_str()
                .unwrap()
                .into(),
            last.to_str().unwrap().into(),
        ];
        let cache = Arc::new(Mutex::new(memory_policy::ImageCache::new(1, 200_000)));
        let images = load_gallery_images(&cache, &paths);
        assert_eq!(images.len(), 3);
        assert_eq!(images[0].as_ref().unwrap().size().width, 192);
        assert!(images[1].is_none());
        assert_eq!(images[2].as_ref().unwrap().size().width, 192);
    }

    #[test]
    fn library_refresh_reuses_existing_thumbnails_without_decoding_files_again() {
        let cache = Arc::new(Mutex::new(memory_policy::ImageCache::new(1, 100_000)));
        let image = slint::Image::from_rgba8(SharedPixelBuffer::new(192, 108));
        let existing = HashMap::from([("existing.png".to_string(), image)]);
        let result = load_gallery_images_reusing(&cache, &["existing.png".into()], &existing);
        assert_eq!(result[0].as_ref().unwrap().size().width, 192);
        assert!(cache.lock().unwrap().get("existing.png").is_none());
    }

    #[test]
    fn restored_image_replaces_an_empty_thumbnail_on_library_refresh() {
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("restored.png");
        image::RgbaImage::new(128, 64).save(&path).unwrap();
        let path = path.to_str().unwrap().to_string();
        let existing = HashMap::from([(path.clone(), slint::Image::default())]);
        let cache = Arc::new(Mutex::new(memory_policy::ImageCache::new(1, 100_000)));
        let result = load_gallery_images_reusing(&cache, &[path], &existing);
        assert_eq!(result[0].as_ref().unwrap().size().width, 192);
    }

    #[test]
    fn preview_resolution_and_original_work_without_retaining_oversized_images() {
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("preview.png");
        image::RgbaImage::new(640, 360).save(&path).unwrap();
        let cache = Arc::new(Mutex::new(memory_policy::ImageCache::new(4, 400_000)));
        let path = path.to_str().unwrap();
        let low = load_image_preview_cached(&cache, path, 240).unwrap();
        assert_eq!((low.size().width, low.size().height), (427, 240));
        let original = load_image_preview_cached(&cache, path, 0).unwrap();
        assert_eq!((original.size().width, original.size().height), (640, 360));
        assert!(
            cache
                .lock()
                .unwrap()
                .get(&format!("preview:0:{path}"))
                .is_none()
        );
        assert_eq!(
            load_image_preview_cached(&cache, path, 240)
                .unwrap()
                .size()
                .height,
            240
        );
    }
}

#[cfg(test)]
mod busqueda_biblica_tests {
    use super::RE_BUSQUEDA;

    fn partes(q: &str) -> Option<(String, String, Option<String>)> {
        RE_BUSQUEDA.captures(q).map(|c| {
            (
                c[1].to_string(),
                c[2].to_string(),
                c.get(3).map(|m| m.as_str().to_string()),
            )
        })
    }

    #[test]
    fn busqueda_acepta_dos_puntos_y_espacio() {
        let esperado = Some(("juan".into(), "3".into(), Some("16".into())));
        assert_eq!(partes("juan 3:16"), esperado);
        assert_eq!(partes("juan 3 16"), esperado);
        assert_eq!(partes("juan 3 : 16"), esperado);
    }

    #[test]
    fn busqueda_con_libro_numerado_y_solo_capitulo() {
        assert_eq!(
            partes("1 juan 3:16"),
            Some(("1 juan".into(), "3".into(), Some("16".into())))
        );
        assert_eq!(partes("juan 3"), Some(("juan".into(), "3".into(), None)));
        assert_eq!(partes("juan 316"), Some(("juan".into(), "316".into(), None)));
    }
}

#[cfg(test)]
mod busqueda_biblia_tests {
    use super::*;

    fn filtrar(busqueda: &str) -> Vec<&'static str> {
        NOMBRES_LIBROS
            .iter()
            .copied()
            .filter(|nombre| libro_coincide(nombre, busqueda))
            .collect()
    }

    #[test]
    fn filters_books_by_first_letters() {
        assert_eq!(
            filtrar("j"),
            [
                "Josué", "Jueces", "Job", "Jeremías", "Joel", "Jonás", "Juan", "1 Juan", "2 Juan",
                "3 Juan", "Judas"
            ]
        );
        assert_eq!(filtrar("JOSUE"), ["Josué"]);
        assert_eq!(filtrar("1 ju"), ["1 Juan"]);
        assert!(filtrar("1").iter().all(|nombre| nombre.starts_with('1')));
        assert_eq!(filtrar("  ").len(), 66);
        assert!(filtrar("xyz").is_empty());
    }

    #[test]
    fn chapter_and_verse_do_not_change_the_filter() {
        for busqueda in ["genesis ", "Génesis 3", "génesis 3:", "Génesis 3:16", "gen 3 16"] {
            assert_eq!(filtrar(busqueda), ["Génesis"], "{busqueda}");
        }
    }

    #[test]
    fn completed_book_name_finds_the_same_book() {
        for (i, nombre) in NOMBRES_LIBROS.iter().enumerate() {
            let consulta = format!("{nombre} 1");
            let partes = RE_BUSQUEDA.captures(&consulta).unwrap();
            assert_eq!(
                buscar_libro_inteligente(&partes[1]),
                Some((i as i32 + 1, nombre.to_string()))
            );
        }
    }
}

#[cfg(test)]
mod cantos_tests {
    use super::*;

    fn estado() -> AppState {
        let cantos_db = Connection::open_in_memory().unwrap();
        cantos_db
            .execute_batch(
                "CREATE TABLE cantos(id INTEGER PRIMARY KEY, titulo TEXT, tono TEXT, categoria TEXT);
                 CREATE TABLE diapositivas(id INTEGER PRIMARY KEY, canto_id INTEGER, orden INTEGER,
                    texto TEXT CHECK(texto <> 'falla'));",
            )
            .unwrap();
        let biblias_db = Connection::open_in_memory().unwrap();
        biblias_db
            .execute_batch(
                "CREATE TABLE versiones(id INTEGER PRIMARY KEY, nombre TEXT);
                 INSERT INTO versiones(nombre) VALUES('Católica'),('ReinaValera1960'),('TLA');",
            )
            .unwrap();
        AppState {
            cantos_db,
            biblias_db,
            versiones: Vec::new(),
            current_version_id: 1,
            chapter_cache: LruCache::new(std::num::NonZeroUsize::new(2).unwrap()),
            biblias_image_paths: Vec::new(),
            cantos_image_paths: Vec::new(),
            biblias_video_paths: Vec::new(),
            cantos_video_paths: Vec::new(),
            user_data_dir: PathBuf::new(),
        }
    }

    #[test]
    fn search_ignores_accents_and_case() {
        let estado = estado();
        for titulo in ["JESÚS es el Señor", "Jesus vive", "Corazo\u{301}n"] {
            assert!(estado.add_canto(titulo, "letra"));
        }
        assert_eq!(estado.get_cantos_filtrados("jesus").len(), 2);
        assert_eq!(estado.get_cantos_filtrados("Jesús").len(), 2);
        assert_eq!(estado.get_cantos_filtrados("senor").len(), 1);
        assert_eq!(estado.get_cantos_filtrados("corazón").len(), 1);
    }

    #[test]
    fn easyworship_import_adds_without_replacing() {
        let canto = |titulo: &str, letra: &str| easyworship::CantoEw {
            titulo: titulo.into(),
            letra: letra.into(),
        };
        let estado = estado();
        assert!(estado.add_canto("Santo", "Santo es Él"));
        assert!(estado.add_canto("Alabaré", "Otra letra"));
        let copia = [
            canto("SANTO", "santo es el,"),
            canto("Alabare", "uno\n\ndos"),
            canto("Nuevo", "tres"),
            canto("Vacío", ""),
        ];
        let resumen = estado.importar_easyworship(&copia).unwrap();
        let esperado = ResumenImportacion {
            nuevos: 2,
            renombrados: 1,
            repetidos: 1,
            sin_letra: 1,
        };
        assert_eq!(resumen, esperado);
        assert_eq!(estado.get_canto_titulo(3), "Alabare (EasyWorship)");
        assert_eq!(estado.get_canto_diapositivas(3).len(), 2);
        assert_eq!(estado.get_canto_diapositivas(2)[0].texto, "Otra letra");
        // Repetir la importación no duplica nada.
        assert_eq!(estado.importar_easyworship(&copia).unwrap().nuevos, 0);
        // Si algo falla, no queda una importación a medias.
        let mala = [canto("Bueno", "ok"), canto("Malo", "falla")];
        assert!(estado.importar_easyworship(&mala).is_err());
        assert_eq!(estado.get_all_cantos().len(), 4);
    }

    /// Con EASYWORSHIP_DB y CANTOS_DB (¡una copia!): importa la base real dos veces.
    #[test]
    #[ignore = "necesita copias reales de EasyWorship y cantos.db"]
    fn imports_real_backup_into_copy() {
        let ruta = PathBuf::from(std::env::var("EASYWORSHIP_DB").unwrap());
        let cantos = easyworship::leer_cantos(&ruta).unwrap();
        let mut estado = estado();
        estado.cantos_db = Connection::open(std::env::var("CANTOS_DB").unwrap()).unwrap();
        let antes = estado.get_all_cantos().len();
        let inicio = std::time::Instant::now();
        let resumen = estado.importar_easyworship(&cantos).unwrap();
        println!("{} en {:?}", resumen.mensaje(), inicio.elapsed());
        assert_eq!(estado.get_all_cantos().len(), antes + resumen.nuevos);
        assert_eq!(estado.importar_easyworship(&cantos).unwrap().nuevos, 0);
    }

    #[test]
    fn failed_save_keeps_previous_lyrics() {
        let estado = estado();
        assert!(estado.add_canto("Original", "uno\n\n\n\ndos"));
        let textos = || -> Vec<(i32, String)> {
            let diapositivas = estado.get_canto_diapositivas(1);
            diapositivas
                .into_iter()
                .map(|d| (d.orden, d.texto))
                .collect()
        };
        let original = vec![(1, "uno".to_string()), (2, "dos".to_string())];
        assert_eq!(textos(), original);
        assert!(!estado.update_canto(1, "Nuevo", "tres\n\nfalla"));
        assert_eq!(estado.get_canto_titulo(1), "Original");
        assert_eq!(textos(), original);
        assert!(!estado.add_canto("Incompleto", "falla"));
        assert_eq!(estado.get_all_cantos().len(), 1);
        assert!(estado.update_canto(1, "Nuevo", "tres"));
        assert_eq!(textos(), vec![(1, "tres".to_string())]);
    }

    #[test]
    fn imported_bible_with_accented_name_is_loaded() {
        let mut estado = estado();
        estado.procesar_versiones();
        assert_eq!(estado.versiones[0].sigla, "RVR");
        let catolica = estado.versiones.iter().find(|v| v.id == 1).unwrap();
        assert_eq!(catolica.sigla, "CATÓ");
        assert_eq!(catolica.nombre_completo, "Católica");
    }
}
