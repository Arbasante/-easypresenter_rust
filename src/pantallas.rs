//! Detección de monitores en píxeles físicos y elección del monitor de proyección.
use display_info::DisplayInfo;
use std::collections::HashMap;

const ROL_PROYECTOR: i32 = 2;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pantalla {
    pub x: i32,
    pub y: i32,
    pub width: u32,
    pub height: u32,
    pub is_primary: bool,
}

pub fn detectar() -> Result<Vec<Pantalla>, String> {
    let lista = DisplayInfo::all().map_err(|error| error.to_string())?;
    Ok(lista
        .iter()
        .map(|d| {
            // En X11 display-info divide posición y tamaño por la escala; en Windows
            // la posición ya es física.
            let escala_posicion = if cfg!(target_os = "linux") {
                d.scale_factor
            } else {
                1.0
            };
            Pantalla {
                x: a_fisico(d.x, escala_posicion),
                y: a_fisico(d.y, escala_posicion),
                width: a_fisico(d.width as i32, d.scale_factor) as u32,
                height: a_fisico(d.height as i32, d.scale_factor) as u32,
                is_primary: d.is_primary,
            }
        })
        .collect())
}

fn a_fisico(valor: i32, escala: f32) -> i32 {
    (valor as f32 * escala).round() as i32
}

/// Respeta el rol "Proyector" elegido por el usuario. Sin él, usa la primera pantalla
/// secundaria libre. Con un solo monitor nunca se elige ninguno: taparía al operador.
pub fn elegir_proyector(pantallas: &[Pantalla], roles: &HashMap<i32, i32>) -> Option<Pantalla> {
    if pantallas.len() < 2 {
        return None;
    }
    let rol = |indice: usize| roles.get(&(indice as i32)).copied().unwrap_or(0);
    if let Some(indice) = (0..pantallas.len()).find(|&i| rol(i) == ROL_PROYECTOR) {
        return Some(pantallas[indice]);
    }
    let hay_primaria = pantallas.iter().any(|p| p.is_primary);
    let secundarias = || {
        pantallas.iter().enumerate().filter(|(_, p)| {
            if hay_primaria {
                !p.is_primary
            } else {
                !(p.x == 0 && p.y == 0)
            }
        })
    };
    secundarias()
        .find(|(i, _)| rol(*i) == 0)
        .or_else(|| secundarias().next())
        .map(|(_, p)| *p)
}

/// Tamaño en píxeles lógicos, la unidad con la que Slint mide y dibuja el texto.
pub fn tamano_logico(width: u32, height: u32, escala: f32) -> (f32, f32) {
    let escala = if escala > 0.0 { escala } else { 1.0 };
    (width as f32 / escala, height as f32 / escala)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pantalla(x: i32, is_primary: bool) -> Pantalla {
        Pantalla {
            x,
            y: 0,
            width: 1920,
            height: 1080,
            is_primary,
        }
    }

    #[test]
    fn projector_role_overrides_default_screen() {
        let pantallas = [
            pantalla(0, true),
            pantalla(1920, false),
            pantalla(3840, false),
        ];
        let sin_roles = HashMap::new();
        assert_eq!(elegir_proyector(&pantallas, &sin_roles), Some(pantallas[1]));
        let roles = HashMap::from([(0, 1), (1, 3), (2, 2)]);
        assert_eq!(elegir_proyector(&pantallas, &roles), Some(pantallas[2]));
        let solo_stage = HashMap::from([(1, 3)]);
        assert_eq!(
            elegir_proyector(&pantallas, &solo_stage),
            Some(pantallas[2])
        );
    }

    #[test]
    fn disconnected_projector_never_selects_the_only_screen() {
        let roles = HashMap::from([(0, 2)]);
        assert_eq!(elegir_proyector(&[pantalla(0, true)], &roles), None);
        assert_eq!(elegir_proyector(&[], &roles), None);
        // Un rol guardado para un monitor desconectado no impide usar otro.
        let pantallas = [pantalla(0, true), pantalla(1920, false)];
        assert_eq!(
            elegir_proyector(&pantallas, &HashMap::from([(5, 2)])),
            Some(pantallas[1])
        );
    }

    #[test]
    fn missing_primary_uses_screen_away_from_origin() {
        let pantallas = [pantalla(0, false), pantalla(1920, false)];
        assert_eq!(
            elegir_proyector(&pantallas, &HashMap::new()),
            Some(pantallas[1])
        );
    }

    #[test]
    fn scaled_coordinates_and_text_area_use_the_right_units() {
        assert_eq!(a_fisico(1280, 1.5), 1920);
        assert_eq!(a_fisico(-1280, 1.5), -1920);
        assert_eq!(tamano_logico(3840, 2160, 3.0), (1280.0, 720.0));
        assert_eq!(tamano_logico(1920, 1080, 0.0), (1920.0, 1080.0));
    }
}
