//! Rutas de medios que GLib puede convertir en URI en cualquier sistema.
use std::path::{Path, PathBuf};

/// `canonicalize` devuelve `\\?\UNC\servidor\recurso` para carpetas de red en Windows.
/// GLib solo entiende la forma normal, `\\servidor\recurso`.
fn sin_prefijo_extendido(ruta: &str) -> String {
    if let Some(red) = ruta.strip_prefix(r"\\?\UNC\") {
        format!(r"\\{red}")
    } else {
        ruta.strip_prefix(r"\\?\").unwrap_or(ruta).to_string()
    }
}

pub fn ruta_absoluta(ruta: &str) -> PathBuf {
    let ruta = Path::new(ruta)
        .canonicalize()
        .unwrap_or_else(|_| PathBuf::from(ruta));
    match ruta.to_str() {
        Some(texto) if cfg!(windows) => PathBuf::from(sin_prefijo_extendido(texto)),
        _ => ruta,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extended_windows_paths_become_regular_paths() {
        assert_eq!(
            sin_prefijo_extendido(r"\\?\UNC\nas\videos\culto.mp4"),
            r"\\nas\videos\culto.mp4"
        );
        assert_eq!(
            sin_prefijo_extendido(r"\\?\C:\Videos\culto.mp4"),
            r"C:\Videos\culto.mp4"
        );
        assert_eq!(
            sin_prefijo_extendido("/home/iglesia/culto.mp4"),
            "/home/iglesia/culto.mp4"
        );
    }

    #[test]
    fn existing_and_missing_files_stay_absolute() {
        let directory = tempfile::tempdir().unwrap();
        let video = directory.path().join("Canción 1.mp4");
        std::fs::write(&video, b"fixture").unwrap();
        for ruta in [video, directory.path().join("falta.mp4")] {
            let resultado = ruta_absoluta(ruta.to_str().unwrap());
            assert!(resultado.is_absolute());
            assert!(!resultado.to_str().unwrap().starts_with(r"\\?\"));
        }
    }
}
