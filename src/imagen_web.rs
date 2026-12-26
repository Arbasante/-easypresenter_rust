//! Imágenes agregadas por enlace: se guardan en el equipo para poder usarlas sin Internet.
use crate::video_web::con_protocolo;
use reqwest::Url;
use std::io::Read;
use std::path::{Path, PathBuf};

const LIMITE: u64 = 40 * 1024 * 1024;

fn leer(cliente: &reqwest::blocking::Client, url: Url) -> Result<(Vec<u8>, Url), String> {
    let respuesta = cliente
        .get(url)
        .send()
        .map_err(|_| "No se pudo abrir el enlace. Revisa la dirección y tu conexión.")?;
    if !respuesta.status().is_success() {
        return Err(format!(
            "El sitio no permitió descargar la imagen (error {}).",
            respuesta.status().as_u16()
        ));
    }
    let final_url = respuesta.url().clone();
    let mut datos = Vec::new();
    respuesta
        .take(LIMITE + 1)
        .read_to_end(&mut datos)
        .map_err(|_| "La descarga de la imagen se interrumpió.")?;
    if datos.len() as u64 > LIMITE {
        return Err("La imagen es demasiado grande (más de 40 MB).".to_string());
    }
    Ok((datos, final_url))
}

/// Imagen principal que una página web declara para compartirse.
fn imagen_de_pagina(html: &str, base: &Url) -> Option<Url> {
    let etiquetas = regex::Regex::new(r"(?is)<meta\s[^>]*>").ok()?;
    let contenido = regex::Regex::new(r#"(?is)\bcontent\s*=\s*["']([^"']+)["']"#).ok()?;
    let nombre = regex::Regex::new(
        r#"(?is)\b(?:property|name)\s*=\s*["'](?:og:image|twitter:image)(?::(?:secure_)?url)?["']"#,
    )
    .ok()?;
    let etiqueta = etiquetas
        .find_iter(html)
        .map(|m| m.as_str())
        .find(|e| nombre.is_match(e))?;
    let valor = contenido.captures(etiqueta)?[1].replace("&amp;", "&");
    base.join(&valor).ok()
}

/// Google Imágenes copia la dirección de su visor; la de la imagen va dentro.
fn direccion(texto: &str) -> Option<Url> {
    let url = Url::parse(&con_protocolo(texto)).ok()?;
    let interna = url
        .query_pairs()
        .find(|(clave, _)| clave == "imgurl")
        .and_then(|(_, valor)| Url::parse(&valor).ok());
    let url = interna.unwrap_or(url);
    (matches!(url.scheme(), "http" | "https") && url.host_str().is_some_and(|h| h.contains('.')))
        .then_some(url)
}

fn guardar(datos: &[u8], carpeta: &Path) -> Result<PathBuf, String> {
    use sha2::{Digest, Sha256};
    const NO_ES_IMAGEN: &str = "Ese enlace no lleva a una imagen.";
    let formato = image::guess_format(datos).map_err(|_| NO_ES_IMAGEN)?;
    let imagen = image::load_from_memory_with_format(datos, formato).map_err(|_| NO_ES_IMAGEN)?;
    let huella: String = Sha256::digest(datos)[..10]
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    let error = |_| "No se pudo guardar la imagen en este equipo.".to_string();
    let carpeta = carpeta.join("imagenes_web");
    std::fs::create_dir_all(&carpeta).map_err(error)?;
    // El contenido manda: muchos enlaces no llevan extensión o llevan una equivocada.
    let extension = match formato {
        image::ImageFormat::Jpeg => "jpg",
        image::ImageFormat::Png => "png",
        image::ImageFormat::WebP => "webp",
        _ => {
            let ruta = carpeta.join(format!("{huella}.png"));
            imagen
                .save_with_format(&ruta, image::ImageFormat::Png)
                .map_err(|_| "No se pudo guardar la imagen en este equipo.".to_string())?;
            return Ok(ruta);
        }
    };
    let ruta = carpeta.join(format!("{huella}.{extension}"));
    std::fs::write(&ruta, datos).map_err(error)?;
    Ok(ruta)
}

/// Descarga la imagen y devuelve su archivo y un nombre para la biblioteca.
pub fn agregar(texto: &str, carpeta: &Path) -> Result<(PathBuf, String), String> {
    let texto = texto.trim();
    if let Some(datos) = texto.strip_prefix("data:image/") {
        let datos = datos
            .split_once(";base64,")
            .and_then(|(_, base64)| crate::decode_base64_data(base64).ok())
            .ok_or("Ese enlace no lleva a una imagen.")?;
        return Ok((guardar(&datos, carpeta)?, "Imagen pegada".to_string()));
    }
    let url = direccion(texto).ok_or("Eso no parece un enlace. Debe empezar por https://")?;
    let cliente = crate::video_web::cliente()?;
    let (mut datos, mut url) = leer(&cliente, url)?;
    if image::guess_format(&datos).is_err() {
        // Pegaron la página donde está la imagen, no la imagen.
        let imagen = imagen_de_pagina(&String::from_utf8_lossy(&datos), &url)
            .ok_or("Ese enlace no lleva a una imagen. Usa «Copiar dirección de imagen».")?;
        (datos, url) = leer(&cliente, imagen)?;
    }
    let ruta = guardar(&datos, carpeta)?;
    let nombre = url
        .path_segments()
        .and_then(|mut partes| partes.next_back().map(str::to_string))
        .filter(|n| !n.is_empty())
        .unwrap_or_else(|| "Imagen de Internet".to_string());
    Ok((ruta, nombre.chars().take(80).collect()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn page_image_is_found_in_any_attribute_order() {
        let base = Url::parse("https://iglesia.org/fotos/1").unwrap();
        for (html, esperada) in [
            (
                r#"<meta property="og:image" content="/a.jpg?x=1&amp;y=2">"#,
                Some("https://iglesia.org/a.jpg?x=1&y=2"),
            ),
            (
                r#"<META content='https://cdn.org/b.png' name='twitter:image'/>"#,
                Some("https://cdn.org/b.png"),
            ),
            (r#"<meta property="og:image:width" content="600">"#, None),
            ("<p>sin imagen</p>", None),
        ] {
            assert_eq!(
                imagen_de_pagina(html, &base).map(String::from).as_deref(),
                esperada,
                "{html}"
            );
        }
    }

    #[test]
    fn addresses_are_validated() {
        assert_eq!(
            direccion("https://www.google.com/imgres?imgurl=https%3A%2F%2Fa.org%2Fc.jpg&h=1")
                .unwrap()
                .as_str(),
            "https://a.org/c.jpg"
        );
        assert_eq!(
            direccion("a.org/c.jpg").unwrap().as_str(),
            "https://a.org/c.jpg"
        );
        for texto in ["", "hola", "file:///C:/secreto.png", "ftp://a.org/b.png"] {
            assert!(direccion(texto).is_none(), "{texto}");
        }
    }

    #[test]
    fn content_decides_format_and_other_formats_become_png() {
        let carpeta = tempfile::tempdir().unwrap();
        let imagen = image::DynamicImage::new_rgb8(3, 2);
        for (formato, extension) in [
            (image::ImageFormat::Jpeg, "jpg"),
            (image::ImageFormat::Bmp, "png"),
        ] {
            let mut datos = std::io::Cursor::new(Vec::new());
            imagen.write_to(&mut datos, formato).unwrap();
            let ruta = guardar(datos.get_ref(), carpeta.path()).unwrap();
            assert_eq!(ruta.extension().unwrap(), extension);
            assert_eq!(image::open(ruta).unwrap().width(), 3);
        }
        assert!(guardar(b"<html>", carpeta.path()).is_err());
    }
}
