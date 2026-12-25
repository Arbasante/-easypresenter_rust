//! Descarga verificada de LibreOffice e instalación con permisos en Windows.
use sha2::{Digest, Sha256};
use std::io::{Read, Write};
use std::path::Path;

const BASE: &str = "https://download.documentfoundation.org/libreoffice/stable/";

/// La carpeta `stable` solo conserva versiones vigentes: una versión fija deja de existir.
fn version_mas_reciente(indice: &str) -> Option<String> {
    indice
        .split("href=\"")
        .skip(1)
        .filter_map(|resto| resto.split('"').next())
        .filter_map(|enlace| {
            let version = enlace.trim_end_matches('/');
            let partes: Vec<u32> = version
                .split('.')
                .map(|parte| parte.parse().ok())
                .collect::<Option<_>>()?;
            (partes.len() == 3).then(|| (partes, version.to_string()))
        })
        .max()
        .map(|(_, version)| version)
}

fn suma_publicada(texto: &str) -> Option<String> {
    let suma = texto.split_whitespace().next()?.to_ascii_lowercase();
    (suma.len() == 64 && suma.bytes().all(|b| b.is_ascii_hexdigit())).then_some(suma)
}

fn obtener(
    cliente: &reqwest::blocking::Client,
    url: &str,
) -> Result<reqwest::blocking::Response, String> {
    cliente
        .get(url)
        .send()
        .and_then(|respuesta| respuesta.error_for_status())
        .map_err(|error| format!("No se pudo descargar {url}: {error}"))
}

fn resolver(cliente: &reqwest::blocking::Client) -> Result<(String, String), String> {
    let indice = obtener(cliente, BASE)?.text().map_err(|e| e.to_string())?;
    let version = version_mas_reciente(&indice).ok_or("No se encontró una versión vigente")?;
    let url = format!("{BASE}{version}/win/x86_64/LibreOffice_{version}_Win_x86-64.msi");
    let suma = obtener(cliente, &format!("{url}.sha256"))?
        .text()
        .map_err(|e| e.to_string())?;
    let suma = suma_publicada(&suma).ok_or("La suma de verificación publicada no es válida")?;
    Ok((url, suma))
}

/// Copia y verifica; un archivo incompleto o alterado nunca llega al instalador.
fn copiar_verificado(
    mut origen: impl Read,
    destino: &mut impl Write,
    esperada: &str,
    mut progreso: impl FnMut(u64),
) -> Result<(), String> {
    let mut resumen = Sha256::new();
    let mut buffer = vec![0u8; 65536];
    let mut descargado = 0;
    loop {
        let n = origen.read(&mut buffer).map_err(|e| e.to_string())?;
        if n == 0 {
            break;
        }
        destino.write_all(&buffer[..n]).map_err(|e| e.to_string())?;
        resumen.update(&buffer[..n]);
        descargado += n as u64;
        progreso(descargado);
    }
    destino.flush().map_err(|e| e.to_string())?;
    let obtenida: String = resumen
        .finalize()
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    if obtenida == esperada {
        Ok(())
    } else {
        Err("La descarga está incompleta o alterada".into())
    }
}

pub fn instalar(mut progreso: impl FnMut(f32)) -> Result<(), String> {
    let cliente = reqwest::blocking::Client::builder()
        .connect_timeout(std::time::Duration::from_secs(20))
        // Sin límite total: el instalador es grande y la conexión puede ser lenta.
        .timeout(None)
        .build()
        .map_err(|e| e.to_string())?;
    let (url, suma) = resolver(&cliente)?;
    let carpeta = tempfile::tempdir().map_err(|e| e.to_string())?;
    let msi = carpeta.path().join("LibreOffice.msi");
    {
        let respuesta = obtener(&cliente, &url)?;
        let total = respuesta.content_length().unwrap_or(0);
        let mut archivo = std::fs::File::create(&msi).map_err(|e| e.to_string())?;
        let mut porcentaje = 0;
        copiar_verificado(respuesta, &mut archivo, &suma, |descargado| {
            // Un aviso por punto porcentual basta y no satura la interfaz.
            if total > 0 && descargado * 100 / total > porcentaje {
                porcentaje = descargado * 100 / total;
                progreso(porcentaje as f32 / 100.0);
            }
        })?;
    }
    instalar_msi(&msi)
}

/// ReadyShow se ejecuta sin privilegios: Windows debe pedir permiso (UAC) para el MSI.
fn instalar_msi(msi: &Path) -> Result<(), String> {
    let mut comando = std::process::Command::new("powershell.exe");
    comando
        .args([
            "-NoProfile",
            "-NonInteractive",
            "-Command",
            "try { $p = Start-Process msiexec.exe -Verb RunAs -Wait -PassThru -ErrorAction Stop \
             -ArgumentList ('/i \"' + $env:READYSHOW_MSI + '\" /passive /norestart'); \
             exit $p.ExitCode } catch { exit 1602 }",
        ])
        .env("READYSHOW_MSI", msi);
    #[cfg(windows)]
    {
        use std::os::windows::process::CommandExt;
        const CREATE_NO_WINDOW: u32 = 0x0800_0000;
        comando.creation_flags(CREATE_NO_WINDOW);
    }
    match comando.status().map_err(|e| e.to_string())?.code() {
        // 3010: instalado correctamente, pendiente de reiniciar.
        Some(0 | 3010) => Ok(()),
        Some(1602) => Err("Se canceló la instalación".into()),
        codigo => Err(format!("El instalador terminó con código {codigo:?}")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn newest_version_is_compared_numerically() {
        let indice = r#"<a href="/">x</a><a href="25.8.7/">a</a><a href="26.8.10/">b</a><a href="26.8.4/">c</a><a href="26.8/">d</a>"#;
        assert_eq!(version_mas_reciente(indice).as_deref(), Some("26.8.10"));
        assert_eq!(version_mas_reciente("<html>404</html>"), None);
    }

    #[test]
    fn altered_or_truncated_download_is_rejected() {
        let suma = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";
        assert_eq!(
            suma_publicada(&format!("{suma}  archivo.msi\n")).as_deref(),
            Some(suma)
        );
        assert_eq!(suma_publicada("<html>"), None);
        let mut salida = Vec::new();
        assert!(copiar_verificado(&b"abc"[..], &mut salida, suma, |_| ()).is_ok());
        assert_eq!(salida, b"abc");
        assert!(copiar_verificado(&b"ab"[..], &mut Vec::new(), suma, |_| ()).is_err());
    }

    #[test]
    #[ignore = "requiere internet"]
    fn published_installer_exists() {
        let cliente = reqwest::blocking::Client::new();
        let (url, suma) = resolver(&cliente).unwrap();
        assert_eq!(suma.len(), 64);
        let respuesta = cliente.head(&url).send().unwrap();
        assert!(respuesta.status().is_success(), "{url}");
        assert!(respuesta.content_length().unwrap_or(0) == 0 || url.ends_with(".msi"));
    }
}
