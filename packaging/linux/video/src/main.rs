//! Muestra la página del reproductor dentro de la ventana de proyección de ReadyShow.
//! Es un programa aparte porque WebKitGTK puede no estar instalado: si no abre,
//! ReadyShow usa el navegador.
//!
//! Uso: readyshow-video VENTANA_X11 DIRECCIÓN ANCHO ALTO CARPETA

#[cfg(target_os = "linux")]
fn main() {
    if let Err(error) = linux::ejecutar() {
        eprintln!("readyshow-video: {error}");
        std::process::exit(1);
    }
}

#[cfg(not(target_os = "linux"))]
fn main() {}

#[cfg(target_os = "linux")]
mod linux {
    use gtk::glib;
    use std::error::Error;
    use wry::raw_window_handle::{
        HandleError, HasWindowHandle, RawWindowHandle, WindowHandle, XlibWindowHandle,
    };

    struct Proyector(std::ffi::c_ulong);

    impl HasWindowHandle for Proyector {
        fn window_handle(&self) -> Result<WindowHandle<'_>, HandleError> {
            let ventana = RawWindowHandle::Xlib(XlibWindowHandle::new(self.0));
            // SAFETY: es la ventana de ReadyShow, que cierra este programa antes que ella.
            Ok(unsafe { WindowHandle::borrow_raw(ventana) })
        }
    }

    pub fn ejecutar() -> Result<(), Box<dyn Error>> {
        let argumentos: Vec<String> = std::env::args().skip(1).collect();
        let [ventana, direccion, ancho, alto, carpeta] = argumentos.as_slice() else {
            return Err("faltan argumentos".into());
        };
        let tamano = wry::dpi::PhysicalSize::new(ancho.parse::<u32>()?, alto.parse::<u32>()?);
        let proyector = Proyector(ventana.parse()?);

        gtk::init()?;
        let mut contexto = wry::WebContext::new(Some(carpeta.into()));
        let _vista = wry::WebViewBuilder::new_with_web_context(&mut contexto)
            .with_bounds(wry::Rect {
                position: wry::dpi::PhysicalPosition::new(0, 0).into(),
                size: tamano.into(),
            })
            .with_background_color((0, 0, 0, 255))
            .with_autoplay(true)
            .with_focused(false)
            // Los marcos del reproductor también pasan por aquí: solo se bloquea salir de él
            // hacia otra página, que siempre abriría una ventana nueva.
            .with_new_window_req_handler(|_, _| wry::NewWindowResponse::Deny)
            .with_url(direccion)
            .build_as_child(&proyector)?;

        // Si ReadyShow se cierra de golpe, este programa queda con otro padre.
        let padre = std::os::unix::process::parent_id();
        glib::timeout_add_seconds_local(1, move || {
            if std::os::unix::process::parent_id() != padre {
                gtk::main_quit();
                return glib::ControlFlow::Break;
            }
            glib::ControlFlow::Continue
        });
        gtk::main();
        Ok(())
    }
}
