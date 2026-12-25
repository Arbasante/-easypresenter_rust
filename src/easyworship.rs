//! Lectura de la base de cantos de EasyWorship (hasta 2009): tablas Paradox
//! `Songs.DB` (títulos) y `Songs.MB` (letras en RTF). Nunca escribe en ellas.
use std::path::{Path, PathBuf};

pub struct CantoEw {
    pub titulo: String,
    /// Estrofas separadas por una línea en blanco, como en el editor de cantos.
    pub letra: String,
}

const DANADO: &str = "El archivo de cantos de EasyWorship está incompleto o dañado.";
const NO_ES_EW: &str = "El archivo no es una base de cantos de EasyWorship. Elige Songs.DB en la carpeta Data de tu copia de seguridad.";

fn u16_en(datos: &[u8], pos: usize) -> Option<usize> {
    let bytes = datos.get(pos..pos.checked_add(2)?)?;
    Some(u16::from_le_bytes([bytes[0], bytes[1]]) as usize)
}

fn u32_en(datos: &[u8], pos: usize) -> Option<usize> {
    Some(u16_en(datos, pos)? | (u16_en(datos, pos.checked_add(2)?)? << 16))
}

/// Windows-1252, la codificación que usa EasyWorship en español.
fn caracter(byte: u8) -> char {
    const ALTOS: [char; 32] = [
        '€', '\u{81}', '‚', 'ƒ', '„', '…', '†', '‡', 'ˆ', '‰', 'Š', '‹', 'Œ', '\u{8d}', 'Ž',
        '\u{8f}', '\u{90}', '‘', '’', '“', '”', '•', '–', '—', '˜', '™', 'š', '›', 'œ', '\u{9d}',
        'ž', 'Ÿ',
    ];
    match byte {
        0x80..=0x9f => ALTOS[(byte - 0x80) as usize],
        _ => byte as char,
    }
}

fn texto_plano(datos: &[u8]) -> String {
    datos
        .iter()
        .take_while(|b| **b != 0)
        .map(|b| caracter(*b))
        .collect()
}

fn rtf_a_texto(rtf: &[u8]) -> String {
    let mut salida = String::new();
    let mut grupos = Vec::new();
    let mut omitir = false;
    // Caracteres de reserva que siguen a cada \uN y no deben repetirse.
    let mut reserva = 1usize;
    let mut saltar = 0usize;
    let mut i = 0;
    while i < rtf.len() {
        let mut emitido = None;
        match rtf[i] {
            b'{' => {
                grupos.push((omitir, reserva));
                saltar = 0;
                i += 1;
            }
            b'}' => {
                (omitir, reserva) = grupos.pop().unwrap_or((false, 1));
                saltar = 0;
                i += 1;
            }
            b'\\' => {
                i += 1;
                let inicio = i;
                while rtf.get(i).is_some_and(u8::is_ascii_alphabetic) {
                    i += 1;
                }
                if i == inicio {
                    match rtf.get(i) {
                        Some(b'\'') => {
                            let byte = rtf
                                .get(i + 1..i + 3)
                                .and_then(|h| std::str::from_utf8(h).ok())
                                .and_then(|h| u8::from_str_radix(h, 16).ok());
                            emitido = byte.map(caracter);
                            i += if byte.is_some() { 2 } else { 0 };
                        }
                        Some(b'*') => omitir = true,
                        Some(b'~') => emitido = Some(' '),
                        Some(b'_') => emitido = Some('-'),
                        Some(b'\r' | b'\n') => emitido = Some('\n'),
                        Some(c @ (b'\\' | b'{' | b'}')) => emitido = Some(*c as char),
                        _ => {}
                    }
                    i += 1;
                } else {
                    let palabra = &rtf[inicio..i];
                    let inicio_num = i;
                    if rtf.get(i) == Some(&b'-') {
                        i += 1;
                    }
                    while rtf.get(i).is_some_and(u8::is_ascii_digit) {
                        i += 1;
                    }
                    let numero = std::str::from_utf8(&rtf[inicio_num..i])
                        .ok()
                        .and_then(|n| n.parse::<i32>().ok());
                    if rtf.get(i) == Some(&b' ') {
                        i += 1;
                    }
                    match palabra {
                        b"fonttbl" | b"colortbl" | b"stylesheet" | b"info" | b"pict"
                        | b"pntext" | b"header" | b"footer" => omitir = true,
                        b"par" | b"line" | b"page" | b"sect" => emitido = Some('\n'),
                        b"tab" => emitido = Some(' '),
                        b"lquote" => emitido = Some('‘'),
                        b"rquote" => emitido = Some('’'),
                        b"ldblquote" => emitido = Some('“'),
                        b"rdblquote" => emitido = Some('”'),
                        b"endash" => emitido = Some('–'),
                        b"emdash" => emitido = Some('—'),
                        b"bullet" => emitido = Some('•'),
                        b"uc" => reserva = numero.unwrap_or(1).max(0) as usize,
                        b"u" => {
                            if !omitir && let Some(n) = numero {
                                // RTF escribe los códigos altos como negativos.
                                salida.extend(char::from_u32(n as u16 as u32));
                            }
                            saltar = reserva;
                            continue;
                        }
                        _ => {}
                    }
                }
            }
            b'\r' | b'\n' | 0 => i += 1,
            byte => {
                emitido = Some(caracter(byte));
                i += 1;
            }
        }
        if let Some(c) = emitido {
            if saltar > 0 {
                saltar -= 1;
            } else if !omitir {
                salida.push(c);
            }
        }
    }
    salida
}

/// Limpia espacios y deja una sola línea en blanco entre estrofas.
fn ordenar_estrofas(texto: &str) -> String {
    let mut salida = String::new();
    let mut pendiente = false;
    for linea in texto.lines() {
        let linea = linea.split_whitespace().collect::<Vec<_>>().join(" ");
        if linea.is_empty() {
            pendiente = true;
            continue;
        }
        if !salida.is_empty() {
            salida.push_str(if pendiente { "\n\n" } else { "\n" });
        }
        pendiente = false;
        salida.push_str(&linea);
    }
    salida
}

/// Contenido de un campo memo: los 10 últimos bytes dicen dónde está en el `.MB`.
fn leer_memo<'a>(campo: &'a [u8], memos: &'a [u8]) -> Option<&'a [u8]> {
    let cabecera = campo.len().checked_sub(10)?;
    let ubicacion = u32_en(campo, cabecera)?;
    let largo = u32_en(campo, cabecera + 4)?;
    if largo <= cabecera {
        return campo.get(..largo);
    }
    let bloque = ubicacion & !0xff;
    let inicio = match memos.get(bloque)? {
        2 => bloque + 9,
        3 => {
            let entrada = bloque + 12 + 5 * (ubicacion & 0xff);
            bloque + *memos.get(entrada)? as usize * 16
        }
        _ => return None,
    };
    memos.get(inicio..inicio.checked_add(largo)?)
}

fn leer_tabla(db: &[u8], memos: &[u8]) -> Result<Vec<CantoEw>, &'static str> {
    let version = *db.get(0x39).ok_or(NO_ES_EW)?;
    let largo_registro = u16_en(db, 0).ok_or(NO_ES_EW)?;
    let cabecera = u16_en(db, 2).ok_or(NO_ES_EW)?;
    let largo_bloque = db[5] as usize * 1024;
    let esperados = u32_en(db, 6).ok_or(NO_ES_EW)?;
    let bloques = u16_en(db, 12).ok_or(NO_ES_EW)?;
    let campos = u16_en(db, 0x21).ok_or(NO_ES_EW)?;
    if !(3..=12).contains(&version) || largo_registro == 0 || largo_bloque == 0 {
        return Err(NO_ES_EW);
    }
    // Tras los tipos van los punteros a los nombres, el nombre de la tabla y los campos.
    let nombre_tabla = if version >= 12 { 261 } else { 79 };
    let nombres = db
        .get(120 + campos * 6 + 4 + nombre_tabla..cabecera)
        .ok_or(NO_ES_EW)?;
    let (mut titulo, mut letra) = (None, None);
    let mut desde = 0;
    for (i, nombre) in nombres.split(|b| *b == 0).take(campos).enumerate() {
        let tipo = db[120 + 2 * i];
        // En los campos BCD (0x17) el tamaño declarado son los decimales.
        let largo = if tipo == 0x17 {
            17
        } else {
            db[121 + 2 * i] as usize
        };
        match nombre {
            b"Title" => titulo = Some(desde..desde + largo),
            b"Words" => letra = Some(desde..desde + largo),
            _ => {}
        }
        desde += largo;
    }
    let (Some(titulo), Some(letra)) = (titulo, letra) else {
        return Err(NO_ES_EW);
    };
    if desde != largo_registro {
        return Err(NO_ES_EW);
    }

    let mut cantos = Vec::new();
    let mut leidos = 0;
    let mut bloque = u16_en(db, 14).ok_or(DANADO)?;
    // El límite evita un bucle sin fin si la cadena de bloques está dañada.
    for _ in 0..bloques {
        if bloque == 0 {
            break;
        }
        let inicio = cabecera + (bloque - 1) * largo_bloque;
        let ultimo = u16_en(db, inicio + 4).ok_or(DANADO)? as u16 as i16;
        let cantidad = if ultimo < 0 {
            0
        } else {
            ultimo as usize / largo_registro + 1
        };
        for n in 0..cantidad {
            let pos = inicio + 6 + n * largo_registro;
            let registro = db.get(pos..pos + largo_registro).ok_or(DANADO)?;
            let datos = leer_memo(&registro[letra.clone()], memos).ok_or(DANADO)?;
            let texto = if datos.starts_with(b"{\\rtf") {
                rtf_a_texto(datos)
            } else {
                texto_plano(datos)
            };
            leidos += 1;
            cantos.push(CantoEw {
                titulo: texto_plano(&registro[titulo.clone()]).trim().to_string(),
                letra: ordenar_estrofas(&texto),
            });
        }
        bloque = u16_en(db, inicio).ok_or(DANADO)?;
    }
    if leidos != esperados {
        return Err(DANADO);
    }
    Ok(cantos)
}

/// Busca un archivo de la misma carpeta sin distinguir mayúsculas (Linux sí las distingue).
fn vecino(archivo: &Path, nombre: &str) -> Option<PathBuf> {
    std::fs::read_dir(archivo.parent()?)
        .ok()?
        .flatten()
        .find(|e| e.file_name().to_string_lossy().eq_ignore_ascii_case(nombre))
        .map(|e| e.path())
}

pub fn leer_cantos(songs_db: &Path) -> Result<Vec<CantoEw>, String> {
    let leer = |ruta: &Path| {
        std::fs::read(ruta).map_err(|e| format!("No se pudo leer {}: {e}", ruta.display()))
    };
    let db = leer(songs_db)?;
    if db.starts_with(b"SQLite format 3") {
        return Err("Esta base es de EasyWorship 6 o posterior; por ahora solo se importan las copias con Songs.DB y Songs.MB.".into());
    }
    let memos = vecino(songs_db, "Songs.MB").ok_or(
        "Falta el archivo Songs.MB, que contiene las letras. Debe estar junto a Songs.DB.",
    )?;
    leer_tabla(&db, &leer(&memos)?).map_err(str::to_string)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rtf_keeps_accents_and_stanzas_only() {
        let rtf = br"{\rtf1\ansi{\fonttbl{\f0 Arial;}}{\*\pnseclvl1{\pntxta{.}}}\pard\plain\fs20 Jes\'fas\tab vive\par \par\par ma\u241?ana\line \{amen\}\par}";
        assert_eq!(
            ordenar_estrofas(&rtf_a_texto(rtf)),
            "Jesús vive\n\nmañana\n{amen}"
        );
    }

    #[test]
    fn damaged_files_are_rejected_without_panicking() {
        assert!(leer_tabla(b"", b"").is_err());
        assert!(leer_tabla(&[7; 5000], &[7; 5000]).is_err());
        assert!(leer_memo(&[255; 250], &[3; 64]).is_none());
    }

    /// EASYWORSHIP_DB=ruta/Songs.DB cargo test easyworship -- --ignored --nocapture
    #[test]
    #[ignore = "necesita una copia real de EasyWorship"]
    fn reads_real_backup() {
        let ruta = PathBuf::from(std::env::var("EASYWORSHIP_DB").unwrap());
        let cantos = leer_cantos(&ruta).unwrap();
        let vacios = cantos.iter().filter(|c| c.letra.is_empty()).count();
        println!("cantos={} sin_letra={vacios}", cantos.len());
        if let Ok(salida) = std::env::var("EASYWORSHIP_SALIDA") {
            let todo: Vec<_> = cantos.iter().map(|c| (&c.titulo, &c.letra)).collect();
            std::fs::write(salida, serde_json::to_string(&todo).unwrap()).unwrap();
        }
        // Un archivo cortado en cualquier punto da error, nunca un cierre inesperado.
        let db = std::fs::read(&ruta).unwrap();
        let memos = std::fs::read(vecino(&ruta, "Songs.MB").unwrap()).unwrap();
        for corte in (0..db.len()).step_by(9973) {
            assert!(leer_tabla(&db[..corte], &memos).is_err());
        }
        assert!(leer_tabla(&db, &memos[..memos.len() / 2]).is_err());
    }
}
