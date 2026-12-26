//! Tipos de letra que agrega el usuario. Se copian a su carpeta de datos, así siguen
//! disponibles aunque se borre el archivo original.
use slint::fontique_011::fontique;
use std::path::{Path, PathBuf};

pub const EXTENSIONES: &[&str] = &["ttf", "otf", "ttc"];

#[derive(Clone)]
pub struct Fuente {
    pub familia: String,
    pub archivo: PathBuf,
}

fn carpeta(datos: &Path) -> PathBuf {
    datos.join("fuentes")
}

fn admitida(ruta: &Path) -> bool {
    ruta.extension()
        .and_then(|e| e.to_str())
        .is_some_and(|e| EXTENSIONES.contains(&e.to_lowercase().as_str()))
}

/// Deja la fuente lista para usarse en todas las ventanas. Devuelve su nombre.
fn registrar(contenido: Vec<u8>) -> Option<String> {
    let mut coleccion = slint::fontique_011::shared_collection();
    let fuentes =
        coleccion.register_fonts(fontique::Blob::new(std::sync::Arc::new(contenido)), None);
    let (familia, _) = fuentes.first()?;
    coleccion.family_name(*familia).map(str::to_string)
}

/// Registra las fuentes guardadas en sesiones anteriores.
pub fn cargar(datos: &Path) -> Vec<Fuente> {
    let Ok(entradas) = std::fs::read_dir(carpeta(datos)) else {
        return Vec::new();
    };
    let mut archivos: Vec<PathBuf> = entradas
        .flatten()
        .map(|e| e.path())
        .filter(|r| admitida(r))
        .collect();
    archivos.sort();
    archivos
        .into_iter()
        .filter_map(|archivo| {
            let familia = registrar(std::fs::read(&archivo).ok()?)?;
            Some(Fuente { familia, archivo })
        })
        .collect()
}

pub fn importar(origen: &Path, datos: &Path) -> Result<Fuente, String> {
    let nombre = origen
        .file_name()
        .ok_or("El archivo no tiene nombre")?
        .to_string_lossy()
        .to_string();
    if !admitida(origen) {
        return Err(format!("{nombre} no es un tipo de letra TTF, OTF o TTC"));
    }
    let contenido =
        std::fs::read(origen).map_err(|error| format!("No se pudo leer {nombre}: {error}"))?;
    let carpeta = carpeta(datos);
    std::fs::create_dir_all(&carpeta)
        .map_err(|error| format!("No se pudo crear la carpeta de letras: {error}"))?;
    let archivo = destino(&carpeta, origen, &contenido);
    let familia = registrar(contenido.clone())
        .ok_or_else(|| format!("{nombre} está dañado o no es un tipo de letra"))?;
    if !archivo.exists() {
        std::fs::write(&archivo, &contenido).map_err(|error| {
            let _ = std::fs::remove_file(&archivo);
            format!("No se pudo guardar {nombre}: {error}")
        })?;
    }
    Ok(Fuente { familia, archivo })
}

/// Reutiliza el archivo si ya está guardado; otro distinto con el mismo nombre no lo reemplaza.
fn destino(carpeta: &Path, origen: &Path, contenido: &[u8]) -> PathBuf {
    let base = origen.file_stem().unwrap_or_default().to_string_lossy();
    let extension = origen.extension().unwrap_or_default().to_string_lossy();
    let mut ruta = carpeta.join(format!("{base}.{extension}"));
    let mut numero = 2;
    while ruta.exists() && std::fs::read(&ruta).ok().as_deref() != Some(contenido) {
        ruta = carpeta.join(format!("{base} {numero}.{extension}"));
        numero += 1;
    }
    ruta
}

/// Nombres para la lista: primero las incluidas y luego las del usuario, sin repetir.
pub fn nombres(incluidas: &[String], importadas: &[Fuente]) -> Vec<String> {
    let mut lista = incluidas.to_vec();
    let mut propias: Vec<&String> = importadas.iter().map(|f| &f.familia).collect();
    propias.sort();
    for familia in propias {
        if !lista.contains(familia) {
            lista.push(familia.clone());
        }
    }
    lista
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn same_name_with_other_content_keeps_both_files() {
        let datos = tempfile::tempdir().unwrap();
        let origen = Path::new("Letra.ttf");
        let primera = destino(datos.path(), origen, b"uno");
        std::fs::write(&primera, b"uno").unwrap();
        assert_eq!(destino(datos.path(), origen, b"uno"), primera);
        assert_eq!(
            destino(datos.path(), origen, b"dos"),
            datos.path().join("Letra 2.ttf")
        );
    }

    #[test]
    fn imported_names_follow_bundled_ones_without_repeats() {
        let fuente = |familia: &str| Fuente {
            familia: familia.into(),
            archivo: PathBuf::new(),
        };
        let lista = nombres(
            &["Inter".into(), "Arimo".into()],
            &[
                fuente("Zeta"),
                fuente("Inter"),
                fuente("Beta"),
                fuente("Beta"),
            ],
        );
        assert_eq!(lista, ["Inter", "Arimo", "Beta", "Zeta"]);
    }

    #[test]
    fn only_font_files_are_accepted() {
        assert!(admitida(Path::new("a.TTF")) && admitida(Path::new("b.otf")));
        assert!(!admitida(Path::new("c.zip")) && !admitida(Path::new("sin_extension")));
    }
}
