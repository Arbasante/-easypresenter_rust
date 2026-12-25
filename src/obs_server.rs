use crate::obs_panel::{self, PanelObs, Texto};
use std::io::{self, Read, Seek, SeekFrom};
use std::sync::{
    atomic::{AtomicBool, AtomicUsize, Ordering},
    Arc, Mutex,
};
use std::thread::{self, JoinHandle};
use std::time::Duration;
use tiny_http::{Header, Method, Request, Response, Server, StatusCode};

#[derive(Clone, Default, serde::Serialize)]
pub struct EstadoOverlay {
    pub session_id: String,
    pub texto: String,
    pub referencia: String,
    pub color_texto: String,  // hex "#rrggbb"
    pub fondo_tipo: String,   // "color" | "imagen" | "video" | "transparente"
    pub fondo_color: String,  // hex, usado si fondo_tipo == "color"
    pub fondo_opacity: f32,   // scrim oscuro sobre la imagen (0.0-1.0)
    pub fondo_ajuste: String, // "cover" | "contain" | "fill"
    #[serde(skip)]
    pub fondo_imagen_bytes: Arc<[u8]>, // bytes crudos del archivo (jpg/png/webp)
    #[serde(skip)]
    pub fondo_imagen_content_type: String, // "image/jpeg", "image/png", etc.
    /// Archivo del que salieron los bytes: ruta, fecha de modificación y tamaño.
    #[serde(skip)]
    fondo_imagen_origen: Option<(String, Option<std::time::SystemTime>, u64)>,
    pub fondo_version: u64, // se incrementa cada vez que cambia la imagen

    // ── Video con audio para OBS ──────────────────────────────────────
    // No transcodificamos nada: el navegador de OBS (Chromium) descarga
    // y decodifica el archivo original vía <video>, igual que en una
    // pestaña normal. Cero costo extra de CPU en esta app.
    pub video_activo: bool,
    #[serde(skip)]
    pub video_ruta: String, // ruta local del archivo en disco (solo servidor)
    #[serde(skip)]
    pub fondo_video_ruta: String,
    pub fondo_video_token: u64,
    pub video_pausado: bool,
    pub video_silenciado: bool,
    pub video_posicion: f64,
    pub video_loop: bool,
    pub video_token: u64, // se incrementa cada vez que cambia el video, para forzar reload
}

impl EstadoOverlay {
    /// Carga la imagen solo si cambió. Así, pasar de estrofa no relee el disco ni
    /// obliga a OBS a descargar otra vez el mismo fondo. Devuelve false si no se pudo leer.
    pub fn usar_imagen(&mut self, ruta: &str, content_type: &str) -> bool {
        let Ok(metadata) = std::fs::metadata(ruta) else {
            return false;
        };
        let origen = Some((ruta.to_string(), metadata.modified().ok(), metadata.len()));
        if self.fondo_imagen_origen == origen && !self.fondo_imagen_bytes.is_empty() {
            return true;
        }
        let Ok(bytes) = std::fs::read(ruta) else {
            return false;
        };
        self.fondo_imagen_bytes = bytes.into();
        self.fondo_imagen_content_type = content_type.to_string();
        self.fondo_imagen_origen = origen;
        self.fondo_version += 1;
        true
    }
}

/// tiny_http despierta su hilo de escucha conectándose a la dirección enlazada, pero
/// Windows no permite conectar a 0.0.0.0 y el puerto quedaba ocupado. Debe llamarse
/// después de liberar el `Server`.
pub fn liberar_puerto(port: Option<u16>) {
    if let Some(port) = port {
        let address = std::net::SocketAddr::from(([127, 0, 0, 1], port));
        let _ = std::net::TcpStream::connect_timeout(&address, Duration::from_millis(250));
    }
}

pub struct ServerHandle {
    server: Option<Arc<Server>>,
    active: Arc<AtomicBool>,
    dispatcher: Option<JoinHandle<()>>,
}

impl ServerHandle {
    pub fn start(
        port: u16,
        state: Arc<Mutex<EstadoOverlay>>,
        panel: Arc<PanelObs>,
    ) -> Result<Self, String> {
        // Bind before reporting success to the UI. Each run owns its own stop flag.
        // tiny_http closes its accept socket asynchronously on Drop. Allow that
        // brief close to finish when the user immediately restarts the server.
        let deadline = std::time::Instant::now() + Duration::from_millis(250);
        let server = loop {
            match Server::http(("0.0.0.0", port)) {
                Ok(server) => break Arc::new(server),
                Err(error) => {
                    let closing = error
                        .downcast_ref::<io::Error>()
                        .is_some_and(|error| error.kind() == io::ErrorKind::AddrInUse);
                    if !closing || std::time::Instant::now() >= deadline {
                        return Err(error.to_string());
                    }
                    thread::sleep(Duration::from_millis(5));
                }
            }
        };
        state.lock().unwrap().session_id = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap_or_default()
            .as_nanos()
            .to_string();
        let active = Arc::new(AtomicBool::new(true));
        let dispatcher_server = Arc::clone(&server);
        let dispatcher_active = Arc::clone(&active);
        let dispatcher = thread::Builder::new()
            .name("obs-http".into())
            .spawn(move || {
                let media_requests = Arc::new(AtomicUsize::new(0));
                while dispatcher_active.load(Ordering::Acquire) {
                    let request = match dispatcher_server.recv_timeout(Duration::from_millis(100)) {
                        Ok(Some(request)) => request,
                        Ok(None) => continue,
                        Err(error) => {
                            eprintln!("Servidor OBS: {error}");
                            break;
                        }
                    };
                    let path = request.url().split('?').next().unwrap_or("");
                    if matches!(path, "/video" | "/fondo-video" | "/fondo")
                        || path.starts_with("/imagen/")
                        || path.starts_with("/medio/")
                        || path.starts_with("/api/")
                    {
                        // A slow media download must never block /status or another OBS source.
                        if media_requests.fetch_add(1, Ordering::AcqRel) >= 16 {
                            media_requests.fetch_sub(1, Ordering::AcqRel);
                            reply(request, 503, "text/plain", b"Demasiadas descargas".to_vec());
                            continue;
                        }
                        let permit = MediaPermit(Arc::clone(&media_requests));
                        let state = Arc::clone(&state);
                        let active = Arc::clone(&dispatcher_active);
                        let panel = Arc::clone(&panel);
                        let _ = thread::Builder::new()
                            .name("obs-media".into())
                            .spawn(move || {
                                let _permit = permit;
                                serve(request, &state, &panel, &active);
                            });
                    } else {
                        serve(request, &state, &panel, &dispatcher_active);
                    }
                }
            })
            .map_err(|error| error.to_string())?;
        Ok(Self {
            server: Some(server),
            active,
            dispatcher: Some(dispatcher),
        })
    }

    #[cfg(test)]
    fn port(&self) -> u16 {
        let server = self.server.as_ref().unwrap();
        server.server_addr().to_ip().unwrap().port()
    }
}

impl Drop for ServerHandle {
    fn drop(&mut self) {
        self.active.store(false, Ordering::Release);
        let Some(server) = self.server.take() else {
            return;
        };
        let port = server.server_addr().to_ip().map(|address| address.port());
        server.unblock();
        if let Some(dispatcher) = self.dispatcher.take() {
            let _ = dispatcher.join();
        }
        drop(server);
        liberar_puerto(port);
    }
}

struct MediaPermit(Arc<AtomicUsize>);
impl Drop for MediaPermit {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::AcqRel);
    }
}

fn header(name: &str, value: &str) -> Header {
    Header::from_bytes(name.as_bytes(), value.as_bytes()).unwrap()
}

fn reply(request: Request, status: u16, mime: &str, body: Vec<u8>) {
    let _ = request.respond(
        Response::from_data(body)
            .with_status_code(status)
            .with_header(header("Content-Type", mime))
            .with_header(header("Cache-Control", "no-store")),
    );
}

/// Texto que se proyecta ahora; un video de biblioteca tapa el texto.
fn que_texto(state: &EstadoOverlay) -> Texto {
    if state.video_activo || state.texto.is_empty() {
        Texto::Nada
    } else if state.referencia.is_empty() {
        // Los cantos se proyectan sin cita.
        Texto::Canto
    } else {
        Texto::Biblia
    }
}

/// Órdenes del panel. Exigen la clave en una cabecera propia: otra página web
/// abierta en el mismo navegador no puede enviarla.
fn serve_api(mut request: Request, path: &str, state: &Mutex<EstadoOverlay>, panel: &PanelObs) {
    const TEXTO: &str = "text/plain; charset=utf-8";
    let autorizado = request
        .headers()
        .iter()
        .find(|h| h.field.equiv("X-Clave"))
        .is_some_and(|h| panel.autorizado(h.value.as_str()));
    if !autorizado {
        reply(request, 401, TEXTO, "Falta la clave del panel.".into());
        return;
    }
    if path == "/api/estado" && *request.method() == Method::Get {
        let (texto, referencia, visible, port) = {
            let state = state.lock().unwrap();
            let visible = que_texto(&state);
            (
                state.texto.clone(),
                state.referencia.clone(),
                visible,
                panel.ajustes().puerto,
            )
        };
        let mut estado = panel.estado(visible);
        let visible = visible != Texto::Nada;
        estado["texto"] = if visible { texto } else { String::new() }.into();
        estado["referencia"] = if visible { referencia } else { String::new() }.into();
        estado["puerto"] = port.into();
        estado["ip"] = ip_local().into();
        let body = estado.to_string().into_bytes();
        reply(request, 200, "application/json; charset=utf-8", body);
        return;
    }
    if path == "/api/fondos" && *request.method() == Method::Get {
        let body = serde_json::to_vec(&panel.fondos()).unwrap_or_default();
        reply(request, 200, "application/json; charset=utf-8", body);
        return;
    }
    if path == "/api/qr" && *request.method() == Method::Get {
        match crate::qr::Qr::nuevo(&enlace_panel(panel)) {
            Some(qr) => reply(request, 200, "image/svg+xml", qr.svg().into_bytes()),
            None => reply(request, 500, TEXTO, Vec::new()),
        }
        return;
    }
    if path == "/api/fondo" && *request.method() == Method::Post {
        // El nombre viaja con %XX porque una cabecera solo admite ASCII.
        let nombre = request
            .headers()
            .iter()
            .find(|h| h.field.equiv("X-Nombre"))
            .map(|h| descodificar(h.value.as_str()))
            .unwrap_or_default();
        // Un envío cortado a la mitad no debe quedar como un fondo roto.
        let anunciado = request.body_length();
        let mut leidos = 0;
        let cuerpo = Contador(request.as_reader(), &mut leidos);
        let resultado = panel.agregar_fondo(&nombre, cuerpo);
        match resultado {
            Ok(id) if anunciado.is_some_and(|n| n != leidos) => {
                let quitar = serde_json::json!({ "accion": "quitar_fondo", "id": id });
                let _ = panel.accion(quitar.to_string().as_bytes());
                reply(request, 400, TEXTO, "El envío se cortó.".into());
            }
            Ok(id) => reply(request, 200, TEXTO, id.into_bytes()),
            Err(error) => reply(request, 400, TEXTO, error.into_bytes()),
        }
        return;
    }
    let limite = match path {
        "/api/accion" => 1024 * 1024,
        _ if path.starts_with("/api/imagen/") => obs_panel::MAX_IMAGEN,
        _ => {
            reply(request, 404, TEXTO, Vec::new());
            return;
        }
    };
    if *request.method() != Method::Post {
        let _ = request.respond(Response::empty(405).with_header(header("Allow", "POST")));
        return;
    }
    let mut cuerpo = Vec::new();
    let leido = request
        .as_reader()
        .take(limite as u64 + 1)
        .read_to_end(&mut cuerpo);
    let resultado = match leido {
        Err(error) => Err(error.to_string()),
        Ok(_) if cuerpo.len() > limite => Err("El archivo es demasiado grande.".into()),
        Ok(_) => match path.strip_prefix("/api/imagen/") {
            Some(tipo) => panel.poner_imagen(tipo, cuerpo),
            None => panel.accion(&cuerpo),
        },
    };
    match resultado {
        Ok(()) => reply(request, 200, TEXTO, Vec::new()),
        Err(error) => reply(request, 400, TEXTO, error.into_bytes()),
    }
}

struct Contador<'a, R>(R, &'a mut usize);
impl<R: Read> Read for Contador<'_, R> {
    fn read(&mut self, bytes: &mut [u8]) -> io::Result<usize> {
        let n = self.0.read(bytes)?;
        *self.1 += n;
        Ok(n)
    }
}

fn descodificar(texto: &str) -> String {
    let mut bytes = Vec::with_capacity(texto.len());
    let mut resto = texto.as_bytes();
    while let [primero, cola @ ..] = resto {
        let hex = cola.get(..2).and_then(|h| std::str::from_utf8(h).ok());
        match hex.and_then(|h| u8::from_str_radix(h, 16).ok()) {
            Some(b) if *primero == b'%' => {
                bytes.push(b);
                resto = &cola[2..];
            }
            _ => {
                bytes.push(*primero);
                resto = cola;
            }
        }
    }
    String::from_utf8_lossy(&bytes).into_owned()
}

/// Dirección del panel para otro equipo o celular de la misma red.
pub fn enlace_panel(panel: &PanelObs) -> String {
    let (ip, puerto) = (ip_local(), panel.ajustes().puerto);
    format!("http://{ip}:{puerto}/panel#clave={}", panel.clave())
}

pub fn ip_local() -> String {
    local_ip_address::local_ip().map_or_else(|_| "127.0.0.1".into(), |ip| ip.to_string())
}

fn serve(
    request: Request,
    state: &Mutex<EstadoOverlay>,
    panel: &PanelObs,
    active: &Arc<AtomicBool>,
) {
    let path = request.url().split('?').next().unwrap_or("").to_owned();
    if path.starts_with("/api/") {
        serve_api(request, &path, state, panel);
        return;
    }
    if !matches!(request.method(), Method::Get | Method::Head) {
        let _ = request.respond(Response::empty(405).with_header(header("Allow", "GET, HEAD")));
        return;
    }
    match path.as_str() {
        "/" | "/index.html" => reply(
            request,
            200,
            "text/html; charset=utf-8",
            include_bytes!("../assets/obs_overlay.html").to_vec(),
        ),
        "/banner" | "/rotulos" | "/unificada" => reply(
            request,
            200,
            "text/html; charset=utf-8",
            include_bytes!("../assets/obs_salida.html").to_vec(),
        ),
        "/panel" => reply(
            request,
            200,
            "text/html; charset=utf-8",
            include_bytes!("../assets/obs_panel.html").to_vec(),
        ),
        "/comun.css" => reply(
            request,
            200,
            "text/css; charset=utf-8",
            include_bytes!("../assets/obs_comun.css").to_vec(),
        ),
        "/comun.js" => reply(
            request,
            200,
            "text/javascript; charset=utf-8",
            include_bytes!("../assets/obs_comun.js").to_vec(),
        ),
        "/editor" => reply(
            request,
            200,
            "text/html; charset=utf-8",
            include_bytes!("../assets/obs_editor.html").to_vec(),
        ),
        _ if path.starts_with("/medio/") => match panel.fondo(&path["/medio/".len()..]) {
            Some(fondo) => serve_archivo(request, &fondo.ruta.to_string_lossy(), active),
            None => reply(request, 404, "text/plain", Vec::new()),
        },
        "/salida" => {
            let (texto, referencia, video, visible) = {
                let e = state.lock().unwrap();
                (
                    e.texto.clone(),
                    e.referencia.clone(),
                    e.video_activo,
                    que_texto(&e),
                )
            };
            let mut salida = panel.salida(visible);
            salida["texto"] = texto.into();
            salida["referencia"] = referencia.into();
            salida["video_activo"] = video.into();
            let body = salida.to_string().into_bytes();
            reply(request, 200, "application/json; charset=utf-8", body);
        }
        "/imagen/franja" | "/imagen/logo" => match panel.imagen(&path["/imagen/".len()..]) {
            Some(imagen) => reply(request, 200, imagen.mime, imagen.bytes.to_vec()),
            None => reply(request, 404, "text/plain", Vec::new()),
        },
        "/status" => {
            let body = serde_json::to_vec(&*state.lock().unwrap()).unwrap();
            reply(request, 200, "application/json; charset=utf-8", body);
        }
        "/fondo" => {
            let (bytes, mime) = {
                let state = state.lock().unwrap();
                if state.fondo_tipo != "imagen" || state.fondo_imagen_bytes.is_empty() {
                    drop(state);
                    reply(request, 404, "text/plain", Vec::new());
                    return;
                }
                (
                    state.fondo_imagen_bytes.clone(),
                    state.fondo_imagen_content_type.clone(),
                )
            };
            let length = bytes.len();
            let _ = request.respond(Response::new(
                StatusCode(200),
                vec![
                    header("Content-Type", &mime),
                    header("Cache-Control", "no-store"),
                ],
                io::Cursor::new(bytes),
                Some(length),
                None,
            ));
        }
        "/video" | "/fondo-video" => {
            let file_path = {
                let state = state.lock().unwrap();
                if path == "/video" && state.video_activo {
                    state.video_ruta.clone()
                } else if path == "/fondo-video" && state.fondo_tipo == "video" {
                    state.fondo_video_ruta.clone()
                } else {
                    String::new()
                }
            };
            serve_archivo(request, &file_path, active);
        }
        _ => reply(request, 404, "text/plain", Vec::new()),
    }
}

/// Inclusive byte range, including open-ended and suffix requests from Chromium.
fn byte_range(value: &str, length: u64) -> Result<(u64, u64), ()> {
    let (start, end) = value
        .strip_prefix("bytes=")
        .ok_or(())?
        .split_once('-')
        .ok_or(())?;
    if length == 0 {
        return Err(());
    }
    if start.is_empty() {
        let suffix: u64 = end.parse().map_err(|_| ())?;
        if suffix == 0 {
            return Err(());
        }
        Ok((length.saturating_sub(suffix), length - 1))
    } else {
        let start: u64 = start.parse().map_err(|_| ())?;
        let end = if end.is_empty() {
            length - 1
        } else {
            end.parse::<u64>().map_err(|_| ())?.min(length - 1)
        };
        if start >= length || start > end {
            return Err(());
        }
        Ok((start, end))
    }
}

struct VideoReader {
    file: io::Take<std::fs::File>,
    active: Arc<AtomicBool>,
}
impl Read for VideoReader {
    fn read(&mut self, bytes: &mut [u8]) -> io::Result<usize> {
        if !self.active.load(Ordering::Acquire) {
            return Ok(0);
        }
        self.file.read(bytes)
    }
}

fn serve_archivo(request: Request, path: &str, active: &Arc<AtomicBool>) {
    let mut file = match std::fs::File::open(path) {
        Ok(file) => file,
        Err(_) => {
            reply(request, 404, "text/plain", Vec::new());
            return;
        }
    };
    let length = match file.metadata() {
        Ok(metadata) => metadata.len(),
        Err(_) => {
            reply(request, 500, "text/plain", Vec::new());
            return;
        }
    };
    let range = request.headers().iter().find(|h| h.field.equiv("Range"));
    let mut headers = vec![
        header("Content-Type", tipo_desde_extension(path)),
        header("Accept-Ranges", "bytes"),
        header("Cache-Control", "no-store"),
    ];
    let (status, start, count) = if let Some(range) = range {
        let (start, end) = match byte_range(range.value.as_str(), length) {
            Ok(range) => range,
            Err(()) => {
                let _ = request.respond(
                    Response::empty(416)
                        .with_header(header("Content-Range", &format!("bytes */{length}"))),
                );
                return;
            }
        };
        headers.push(header(
            "Content-Range",
            &format!("bytes {start}-{end}/{length}"),
        ));
        (206, start, end - start + 1)
    } else {
        (200, 0, length)
    };
    if file.seek(SeekFrom::Start(start)).is_err() {
        reply(request, 500, "text/plain", Vec::new());
        return;
    }
    let reader = VideoReader {
        file: file.take(count),
        active: Arc::clone(active),
    };
    let _ = request.respond(Response::new(
        StatusCode(status),
        headers,
        reader,
        usize::try_from(count).ok(),
        None,
    ));
}

fn tipo_desde_extension(path: &str) -> &'static str {
    let ext = std::path::Path::new(path)
        .extension()
        .and_then(|e| e.to_str())
        .unwrap_or("")
        .to_lowercase();
    match ext.as_str() {
        "webm" => "video/webm",
        "mov" => "video/quicktime",
        "mkv" => "video/x-matroska",
        "png" => "image/png",
        "jpg" | "jpeg" => "image/jpeg",
        "webp" => "image/webp",
        "gif" => "image/gif",
        _ => "video/mp4",
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use reqwest::blocking::Client;
    use std::io::Write;
    use std::net::TcpStream;

    fn panel() -> Arc<PanelObs> {
        let carpeta = tempfile::tempdir().unwrap();
        Arc::new(PanelObs::cargar(carpeta.path()))
    }

    fn client() -> Client {
        Client::builder()
            .no_proxy()
            .timeout(Duration::from_secs(2))
            .build()
            .unwrap()
    }

    #[test]
    fn serves_text_images_video_ranges_and_background_video() {
        let directory = tempfile::tempdir().unwrap();
        let video_path = directory.path().join("video.mp4");
        std::fs::write(&video_path, b"0123456789").unwrap();
        let state = Arc::new(Mutex::new(EstadoOverlay {
            texto: "Canción\n\"Amén\" <texto>".into(),
            referencia: "Juan 3:16".into(),
            fondo_tipo: "imagen".into(),
            fondo_imagen_bytes: b"image fixture".to_vec().into(),
            fondo_imagen_content_type: "image/png".into(),
            video_activo: true,
            video_ruta: video_path.to_str().unwrap().into(),
            ..Default::default()
        }));
        let server = ServerHandle::start(0, Arc::clone(&state), panel()).unwrap();
        let url = format!("http://127.0.0.1:{}", server.port());
        let client = client();
        let page = client.get(&url).send().unwrap();
        assert_eq!(page.status(), 200);
        assert!(page.text().unwrap().contains("/fondo-video?v="));
        let response = client.get(format!("{url}/status")).send().unwrap();
        assert_eq!(response.headers()["cache-control"], "no-store");
        let status: serde_json::Value = response.json().unwrap();
        assert_eq!(status["texto"], state.lock().unwrap().texto);
        assert!(status.get("video_ruta").is_none());
        assert!(status.get("fondo_imagen_bytes").is_none());
        let image = client.get(format!("{url}/fondo?v=1")).send().unwrap();
        assert_eq!(image.headers()["content-type"], "image/png");
        assert_eq!(image.bytes().unwrap().as_ref(), b"image fixture");
        for (range, expected, content_range) in [
            ("bytes=2-5", "2345", "bytes 2-5/10"),
            ("bytes=7-", "789", "bytes 7-9/10"),
            ("bytes=-3", "789", "bytes 7-9/10"),
            ("bytes=7-99", "789", "bytes 7-9/10"),
        ] {
            let response = client
                .get(format!("{url}/video?v=1"))
                .header("Range", range)
                .send()
                .unwrap();
            assert_eq!(response.status(), 206);
            assert_eq!(response.headers()["content-range"], content_range);
            assert_eq!(response.text().unwrap(), expected);
        }
        let head = client.head(format!("{url}/video")).send().unwrap();
        assert_eq!(head.status(), 200);
        assert_eq!(head.headers()["content-length"], "10");
        assert!(head.bytes().unwrap().is_empty());
        let full = client.get(format!("{url}/video")).send().unwrap();
        assert_eq!(full.status(), 200);
        assert_eq!(full.text().unwrap(), "0123456789");
        for range in [
            "bytes=99-",
            "bytes=4-2",
            "bytes=-0",
            "bytes=oops",
            "bytes=0-1,3-4",
        ] {
            let response = client
                .get(format!("{url}/video"))
                .header("Range", range)
                .send()
                .unwrap();
            assert_eq!(response.status(), 416);
            assert_eq!(response.headers()["content-range"], "bytes */10");
        }
        {
            let mut state = state.lock().unwrap();
            state.video_activo = false;
            state.fondo_tipo = "video".into();
            state.fondo_video_ruta = video_path.to_str().unwrap().into();
            state.texto = "Nuevo texto".into();
        }
        assert_eq!(
            client.get(format!("{url}/video")).send().unwrap().status(),
            404
        );
        assert_eq!(
            client
                .get(format!("{url}/fondo-video"))
                .send()
                .unwrap()
                .text()
                .unwrap(),
            "0123456789"
        );
        let status: serde_json::Value = client
            .get(format!("{url}/status"))
            .send()
            .unwrap()
            .json()
            .unwrap();
        assert_eq!(status["texto"], "Nuevo texto");
        assert_eq!(
            client
                .get(format!("{url}/missing"))
                .send()
                .unwrap()
                .status(),
            404
        );
    }

    #[test]
    fn panel_needs_the_key_and_drives_the_obs_sources() {
        let carpeta = tempfile::tempdir().unwrap();
        let panel = Arc::new(PanelObs::cargar(carpeta.path()));
        let state = Arc::new(Mutex::new(EstadoOverlay {
            texto: "Santo".into(),
            ..Default::default()
        }));
        let server = ServerHandle::start(0, Arc::clone(&state), Arc::clone(&panel)).unwrap();
        let url = format!("http://127.0.0.1:{}", server.port());
        let client = client();
        let post = |ruta: &str, clave: &str, cuerpo: Vec<u8>| {
            let peticion = client.post(format!("{url}{ruta}")).header("X-Clave", clave);
            peticion.body(cuerpo).send().unwrap()
        };
        let ocultar = br#"{"accion":"capa","capa":"banner","valor":false}"#.to_vec();
        assert_eq!(post("/api/accion", "mala", ocultar.clone()).status(), 401);
        assert_eq!(
            client
                .get(format!("{url}/api/estado"))
                .send()
                .unwrap()
                .status(),
            401
        );
        assert_eq!(
            client
                .post(format!("{url}/status"))
                .send()
                .unwrap()
                .status(),
            405
        );
        let salida = || -> serde_json::Value {
            let respuesta = client.get(format!("{url}/salida")).send().unwrap();
            respuesta.json().unwrap()
        };
        assert_eq!(salida()["ver_banner"], true);
        let clave = panel.clave();
        assert_eq!(post("/api/accion", &clave, ocultar).status(), 200);
        assert_eq!(salida()["ver_banner"], false);
        assert!(!salida().to_string().contains(&clave));
        assert_eq!(post("/api/accion", &clave, b"{}".to_vec()).status(), 400);
        assert_eq!(
            post("/api/imagen/logo", &clave, b"texto".to_vec()).status(),
            400
        );
        let png = b"\x89PNG\r\n\x1a\nresto".to_vec();
        assert_eq!(post("/api/imagen/logo", &clave, png.clone()).status(), 200);
        let logo = client.get(format!("{url}/imagen/logo")).send().unwrap();
        assert_eq!(logo.headers()["content-type"], "image/png");
        assert_eq!(logo.bytes().unwrap().as_ref(), png);
        for pagina in ["banner", "rotulos", "unificada", "panel", "editor"] {
            let respuesta = client.get(format!("{url}/{pagina}")).send().unwrap();
            assert!(respuesta.text().unwrap().contains("ReadyShow"));
        }

        let fondo = |clave: &str| {
            let envio = client
                .post(format!("{url}/api/fondo"))
                .header("X-Clave", clave);
            envio
                .header("X-Nombre", "Oraci%C3%B3n.png")
                .body("0123456789")
                .send()
                .unwrap()
        };
        assert_eq!(fondo("mala").status(), 401);
        let id = fondo(&clave).text().unwrap();
        let medio = client
            .get(format!("{url}/medio/{id}"))
            .header("Range", "bytes=2-4");
        let medio = medio.send().unwrap();
        assert_eq!(
            (medio.status().as_u16(), &medio.headers()["content-type"]),
            (206, &"image/png".parse().unwrap())
        );
        assert_eq!(medio.text().unwrap(), "234");
        assert_eq!(
            client
                .get(format!("{url}/medio/../obs.json"))
                .send()
                .unwrap()
                .status(),
            404
        );
        assert_eq!(
            client
                .get(format!("{url}/api/fondos"))
                .send()
                .unwrap()
                .status(),
            401
        );
        let con_clave = |ruta: &str| {
            let respuesta = client
                .get(format!("{url}{ruta}"))
                .header("X-Clave", &clave)
                .send();
            respuesta.unwrap().text().unwrap()
        };
        assert!(con_clave("/api/fondos").contains("Oración.png"));
        assert!(con_clave("/api/qr").starts_with("<svg"));
    }

    #[test]
    fn stop_releases_port_without_needing_a_request_and_occupied_port_is_reported() {
        let state = Arc::new(Mutex::new(EstadoOverlay::default()));
        let server = ServerHandle::start(0, Arc::clone(&state), panel()).unwrap();
        let port = server.port();
        assert!(ServerHandle::start(port, Arc::clone(&state), panel()).is_err());
        drop(server);
        let restarted =
            ServerHandle::start(port, state, panel()).expect("port released immediately");
        assert_eq!(
            client()
                .get(format!("http://127.0.0.1:{port}/status"))
                .send()
                .unwrap()
                .status(),
            200
        );
        drop(restarted);
    }

    #[test]
    fn unchanged_background_is_not_read_or_downloaded_again() {
        let directory = tempfile::tempdir().unwrap();
        let first = directory.path().join("a.png");
        let second = directory.path().join("b.png");
        std::fs::write(&first, b"uno").unwrap();
        std::fs::write(&second, b"segundo").unwrap();
        let (first, second) = (first.to_str().unwrap(), second.to_str().unwrap());
        let mut state = EstadoOverlay::default();
        assert!(state.usar_imagen(first, "image/png"));
        let (version, bytes) = (state.fondo_version, state.fondo_imagen_bytes.clone());
        assert!(state.usar_imagen(first, "image/png"));
        assert_eq!(state.fondo_version, version);
        assert!(Arc::ptr_eq(&bytes, &state.fondo_imagen_bytes));
        assert!(state.usar_imagen(second, "image/png"));
        assert_eq!(&*state.fondo_imagen_bytes, b"segundo");
        assert!(state.fondo_version > version);
        // Un fondo sin imagen vacía los bytes: al volver hay que cargarlos otra vez.
        state.fondo_imagen_bytes = Default::default();
        assert!(state.usar_imagen(second, "image/png"));
        assert_eq!(&*state.fondo_imagen_bytes, b"segundo");
        assert!(!state.usar_imagen("no-existe.png", "image/png"));
    }

    #[test]
    fn slow_video_client_does_not_block_status_updates() {
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("large.mp4");
        let file = std::fs::File::create(&path).unwrap();
        file.set_len(128 * 1024 * 1024).unwrap();
        let state = Arc::new(Mutex::new(EstadoOverlay {
            video_activo: true,
            video_ruta: path.to_str().unwrap().into(),
            ..Default::default()
        }));
        let server = ServerHandle::start(0, Arc::clone(&state), panel()).unwrap();
        let mut slow = TcpStream::connect(("127.0.0.1", server.port())).unwrap();
        slow.set_read_timeout(Some(Duration::from_secs(2))).unwrap();
        write!(
            slow,
            "GET /video HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n"
        )
        .unwrap();
        let mut first = [0; 128];
        assert!(slow.read(&mut first).unwrap() > 0);
        state.lock().unwrap().texto = "Texto mientras descarga el video".into();
        let status: serde_json::Value = client()
            .get(format!("http://127.0.0.1:{}/status", server.port()))
            .send()
            .unwrap()
            .json()
            .unwrap();
        assert_eq!(status["texto"], "Texto mientras descarga el video");
        drop(slow);
    }
}
