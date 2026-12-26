//! Pantalla pequeña de previsualización: lo mismo que se ve en la proyección, con su fondo.
use super::*;

/// Copia de los fotogramas del fondo en vivo: reducida y a 15 por segundo, para no
/// decodificar dos veces el mismo video.
static COPIAR: AtomicBool = AtomicBool::new(false);
static DESTINO: Mutex<Option<slint::Weak<AppWindow>>> = Mutex::new(None);
static ULTIMA_COPIA: Mutex<Option<std::time::Instant>> = Mutex::new(None);
const ANCHO_VIDEO: u32 = 480;

type Fotograma = SharedPixelBuffer<slint::Rgba8Pixel>;

fn reducir(origen: &Fotograma) -> Fotograma {
    let paso = origen.width().div_ceil(ANCHO_VIDEO).max(1);
    if paso == 1 {
        return origen.clone();
    }
    let (ancho, alto) = (origen.width() / paso, (origen.height() / paso).max(1));
    let mut copia = Fotograma::new(ancho, alto);
    let pixeles = origen.as_slice();
    for (y, fila) in copia
        .make_mut_slice()
        .chunks_exact_mut(ancho as usize)
        .enumerate()
    {
        let inicio = y * paso as usize * origen.width() as usize;
        for (x, pixel) in fila.iter_mut().enumerate() {
            *pixel = pixeles[inicio + x * paso as usize];
        }
    }
    copia
}

/// La llama el reproductor del fondo en vivo con cada fotograma.
pub fn copiar_fotograma(pixeles: &Fotograma) {
    if !COPIAR.load(Ordering::Relaxed) {
        return;
    }
    {
        let mut ultima = ULTIMA_COPIA.lock().unwrap();
        if ultima.is_some_and(|t| t.elapsed() < std::time::Duration::from_millis(60)) {
            return;
        }
        *ultima = Some(std::time::Instant::now());
    }
    let Some(destino) = DESTINO.lock().unwrap().clone() else {
        return;
    };
    let copia = reducir(pixeles);
    let _ = destino.upgrade_in_event_loop(move |ui| {
        if COPIAR.load(Ordering::Relaxed) {
            ui.set_previa_video(slint::Image::from_rgba8(copia));
        }
    });
}

/// Video de fondo propio, pequeño y sin sonido, para previsualizar sin proyectar.
#[derive(Default)]
struct VideoFondo {
    ruta: String,
    reproductor: Option<gst::Element>,
}

impl VideoFondo {
    fn reproducir(&mut self, ruta: &str, ui: slint::Weak<AppWindow>) {
        if self.ruta == ruta && self.reproductor.is_some() {
            return;
        }
        self.detener();
        match Self::crear(ruta, ui) {
            Ok(reproductor) => {
                self.ruta = ruta.to_string();
                self.reproductor = Some(reproductor);
            }
            Err(error) => eprintln!("No se pudo previsualizar el fondo {ruta}: {error}"),
        }
    }

    fn crear(
        ruta: &str,
        ui: slint::Weak<AppWindow>,
    ) -> std::result::Result<gst::Element, Box<dyn std::error::Error>> {
        let uri = gst::glib::filename_to_uri(media_path::ruta_absoluta(ruta), None)?;
        let salida = gst::parse::bin_from_description(
            &format!(
                "videorate drop-only=true ! videoscale ! videoconvert ! \
                 video/x-raw,format=RGBA,width=[1,{ANCHO_VIDEO}],pixel-aspect-ratio=1/1,framerate=[0/1,15/1] ! \
                 appsink name=salida max-buffers=1 drop=true enable-last-sample=false"
            ),
            true,
        )?;
        let appsink = salida
            .by_name("salida")
            .and_then(|e| e.downcast::<gst_app::AppSink>().ok())
            .ok_or("sin salida")?;
        let mut info = None;
        let cola = Arc::new(memory_policy::LatestFrame::default());
        appsink.set_callbacks(
            gst_app::AppSinkCallbacks::builder()
                .new_sample(move |appsink| {
                    if let Some(pixeles) = appsink
                        .pull_sample()
                        .ok()
                        .and_then(|muestra| preview_pixel_buffer(&muestra, &mut info))
                    {
                        let ui = ui.clone();
                        queue_video_frame(&cola, pixeles, move |pixeles| {
                            if let Some(ui) = ui.upgrade() {
                                ui.set_previa_video(slint::Image::from_rgba8(pixeles));
                            }
                        });
                    }
                    Ok(gst::FlowSuccess::Ok)
                })
                .build(),
        );
        let reproductor = gst::ElementFactory::make("playbin")
            .property("uri", &uri)
            .property("video-sink", &salida)
            .build()?;
        reproductor.set_property_from_str("flags", "video");
        // Volver a poner la misma dirección antes del final lo repite sin cortes.
        reproductor.connect("about-to-finish", false, move |valores| {
            if let Ok(elemento) = valores[0].get::<gst::Element>() {
                elemento.set_property("uri", &uri);
            }
            None
        });
        if let Some(bus) = reproductor.bus() {
            bus.set_sync_handler(|_, _| gst::BusSyncReply::Drop);
        }
        if let Err(error) = reproductor.set_state(gst::State::Playing) {
            let _ = reproductor.set_state(gst::State::Null);
            return Err(error.into());
        }
        Ok(reproductor)
    }

    fn detener(&mut self) {
        self.ruta.clear();
        if let Some(reproductor) = self.reproductor.take() {
            let _ = reproductor.set_state(gst::State::Null);
        }
    }
}

enum Contenido {
    Nada,
    Texto { texto: String, referencia: String },
    Imagen { imagen: slint::Image, aspecto: SharedString },
}

pub struct Previa {
    ui: slint::Weak<AppWindow>,
    proyector: slint::Weak<ProjectorWindow>,
    medidor: slint::Weak<MedidorWindow>,
    pantalla: Arc<Mutex<Option<(i32, i32, u32, u32)>>>,
    fondo_en_vivo: Arc<Mutex<NativeVideoPlayer>>,
    modo_en_vivo: Arc<Mutex<String>>,
    contenido: RefCell<Contenido>,
    vivo: std::cell::Cell<bool>,
    video: RefCell<VideoFondo>,
}

impl Previa {
    pub fn new(
        ui: &AppWindow,
        proyector: &ProjectorWindow,
        medidor: &MedidorWindow,
        pantalla: &Arc<Mutex<Option<(i32, i32, u32, u32)>>>,
        fondo_en_vivo: &Arc<Mutex<NativeVideoPlayer>>,
        modo_en_vivo: &Arc<Mutex<String>>,
    ) -> Rc<Self> {
        *DESTINO.lock().unwrap() = Some(ui.as_weak());
        Rc::new(Self {
            ui: ui.as_weak(),
            proyector: proyector.as_weak(),
            medidor: medidor.as_weak(),
            pantalla: Arc::clone(pantalla),
            fondo_en_vivo: Arc::clone(fondo_en_vivo),
            modo_en_vivo: Arc::clone(modo_en_vivo),
            contenido: RefCell::new(Contenido::Nada),
            vivo: std::cell::Cell::new(false),
            video: RefCell::default(),
        })
    }

    pub fn mostrar_texto(&self, texto: &str, referencia: &str, vivo: bool) {
        self.contenido.replace(Contenido::Texto {
            texto: texto.to_string(),
            referencia: referencia.to_string(),
        });
        self.vivo.set(vivo);
        self.refrescar();
    }

    /// Página o imagen que se acaba de proyectar.
    pub fn mostrar_imagen(&self, imagen: slint::Image, aspecto: &str) {
        self.contenido.replace(Contenido::Imagen {
            imagen,
            aspecto: aspecto.into(),
        });
        self.vivo.set(true);
        self.refrescar();
    }

    /// Se proyecta un video: tiene su propia previsualización grande.
    pub fn en_vivo_otra_cosa(&self) {
        if self.vivo.replace(false) {
            self.contenido.replace(Contenido::Nada);
        }
        self.refrescar();
    }

    /// Para llamar desde el inicio de un cambio de estilos: actualiza cuando ya terminó.
    pub fn refrescar_luego(self: &Rc<Self>) {
        let previa = Rc::clone(self);
        slint::Timer::single_shot(std::time::Duration::ZERO, move || previa.refrescar());
    }

    pub fn refrescar(&self) {
        let (Some(ui), Some(p), Some(medidor)) = (
            self.ui.upgrade(),
            self.proyector.upgrade(),
            self.medidor.upgrade(),
        ) else {
            return;
        };
        let (ancho, alto) = area_proyeccion(&p, *self.pantalla.lock().unwrap());
        let negro = slint::Color::from_rgb_u8(0, 0, 0);
        let vivo = self.vivo.get();
        let mut c = ContenidoPrevia {
            estado: if vivo { "vivo" } else { "previa" }.into(),
            fuente: ui.get_proyeccion_font_family(),
            ancho,
            alto,
            fondo: "color".into(),
            color_fondo: negro,
            margen_izquierdo: ui.get_margen_izquierdo(),
            margen_derecho: ui.get_margen_derecho(),
            margen_superior: ui.get_margen_superior(),
            margen_inferior: ui.get_margen_inferior(),
            ..Default::default()
        };
        // Ruta del video de fondo, si lo hay.
        let mut video = String::new();
        let mut modo = "";
        match &mut *self.contenido.borrow_mut() {
            Contenido::Nada => c.estado = "".into(),
            Contenido::Imagen { imagen, aspecto } => {
                c.fondo = "imagen".into();
                c.aspecto = aspecto.clone();
                c.imagen = imagen.clone();
            }
            Contenido::Texto { texto, referencia } => {
                if vivo {
                    // Editar un canto cambia el texto que ya está proyectado.
                    *texto = p.get_texto_proyeccion().to_string();
                }
                let biblia = !referencia.is_empty();
                modo = if biblia { "biblias" } else { "cantos" };
                let (tipo, color, opacidad, imagen, hay_imagen, ruta, escala) = if biblia {
                    (
                        ui.get_biblias_bg_type(),
                        ui.get_biblias_font_color(),
                        ui.get_biblias_fondo_opacity(),
                        ui.get_biblias_bg_image(),
                        ui.get_biblias_has_image(),
                        ui.get_biblias_video_path(),
                        ui.get_biblias_font_scale(),
                    )
                } else {
                    (
                        ui.get_cantos_bg_type(),
                        ui.get_cantos_font_color(),
                        ui.get_cantos_fondo_opacity(),
                        ui.get_cantos_bg_image(),
                        ui.get_cantos_has_image(),
                        ui.get_cantos_video_path(),
                        ui.get_cantos_font_scale(),
                    )
                };
                c.color_texto = color;
                match tipo.as_str() {
                    "blanco" => c.color_fondo = slint::Color::from_rgb_u8(255, 255, 255),
                    "imagen" => {
                        c.opacidad = opacidad;
                        if hay_imagen {
                            c.fondo = "imagen".into();
                            c.aspecto = "rellenar".into();
                            c.imagen = imagen;
                        }
                    }
                    "video" => {
                        c.opacidad = opacidad;
                        if !ruta.is_empty() {
                            c.fondo = "video".into();
                            video = ruta.to_string();
                        }
                    }
                    _ => {}
                }
                let calcular = if biblia {
                    calcular_font_size_versiculo
                } else {
                    calcular_font_size_canto
                };
                c.letra = calcular(
                    &medidor,
                    texto,
                    ancho,
                    alto,
                    escala,
                    c.margen_izquierdo,
                    c.margen_derecho,
                    c.margen_superior,
                    c.margen_inferior,
                    &c.fuente,
                );
                c.texto = texto.as_str().into();
                c.referencia = referencia.as_str().into();
            }
        }

        // Oculta no gasta nada. Si el mismo fondo ya se proyecta, se copian sus fotogramas.
        let con_video = !video.is_empty() && !ui.get_previa_oculta();
        let compartido = con_video
            && *self.modo_en_vivo.lock().unwrap() == modo
            && self.fondo_en_vivo.lock().unwrap().pipeline.is_some();
        COPIAR.store(compartido, Ordering::Relaxed);
        let mut propio = self.video.borrow_mut();
        if con_video && !compartido {
            propio.reproducir(&video, self.ui.clone());
        } else {
            propio.detener();
        }
        if !con_video {
            ui.set_previa_video(slint::Image::default());
        }
        ui.set_previa(c);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn frames_shrink_without_losing_proportions() {
        let mut grande = Fotograma::new(1920, 1080);
        grande.make_mut_slice()[4 * 1920 + 4].g = 200;
        let copia = reducir(&grande);
        assert_eq!((copia.width(), copia.height()), (480, 270));
        assert_eq!(copia.as_slice()[480 + 1].g, 200);
        assert_eq!(reducir(&Fotograma::new(320, 240)).width(), 320);
        assert_eq!(reducir(&Fotograma::new(1000, 1)).height(), 1);
    }
}
