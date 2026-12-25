//! Generador de códigos QR para enlaces: modo byte, corrección media, versiones 1 a 10
//! (hasta 213 caracteres, de sobra para una dirección local con su clave).

pub struct Qr {
    pub lado: usize,
    modulos: Vec<bool>,
    fijos: Vec<bool>,
}

// Por versión: total de palabras, corrección por bloque y número de bloques (nivel M).
const TABLA: [(usize, usize, usize); 10] = [
    (26, 10, 1),
    (44, 16, 1),
    (70, 26, 1),
    (100, 18, 2),
    (134, 24, 2),
    (172, 16, 4),
    (196, 18, 4),
    (242, 22, 4),
    (292, 22, 5),
    (346, 26, 5),
];
const ALINEACION: [&[usize]; 10] = [
    &[],
    &[6, 18],
    &[6, 22],
    &[6, 26],
    &[6, 30],
    &[6, 34],
    &[6, 22, 38],
    &[6, 24, 42],
    &[6, 26, 46],
    &[6, 28, 50],
];

/// Producto en GF(256) con el polinomio 0x11D.
fn producto(x: u8, y: u8) -> u8 {
    let mut z = 0u16;
    for i in (0..8).rev() {
        z = (z << 1) ^ ((z >> 7) * 0x11d);
        z ^= ((y as u16 >> i) & 1) * x as u16;
    }
    z as u8
}

fn correccion(datos: &[u8], grado: usize) -> Vec<u8> {
    let mut divisor = vec![0u8; grado];
    divisor[grado - 1] = 1;
    let mut raiz = 1u8;
    for _ in 0..grado {
        for j in 0..grado {
            divisor[j] = producto(divisor[j], raiz);
            if j + 1 < grado {
                divisor[j] ^= divisor[j + 1];
            }
        }
        raiz = producto(raiz, 2);
    }
    let mut resto = vec![0u8; grado];
    for dato in datos {
        let factor = dato ^ resto.remove(0);
        resto.push(0);
        for (r, d) in resto.iter_mut().zip(&divisor) {
            *r ^= producto(*d, factor);
        }
    }
    resto
}

fn palabras(texto: &[u8], version: usize) -> Vec<u8> {
    let (total, ecc, bloques) = TABLA[version - 1];
    let capacidad = total - ecc * bloques;
    let mut bits: Vec<bool> = Vec::new();
    let mut anadir = |valor: usize, cantidad: usize| {
        bits.extend((0..cantidad).rev().map(|i| valor >> i & 1 == 1));
    };
    anadir(0b0100, 4);
    anadir(texto.len(), if version < 10 { 8 } else { 16 });
    texto.iter().for_each(|b| anadir(*b as usize, 8));
    let fin = (bits.len() + 4).min(capacidad * 8);
    bits.resize(fin.div_ceil(8) * 8, false);
    let mut datos: Vec<u8> = bits
        .chunks(8)
        .map(|c| c.iter().fold(0, |n, b| n << 1 | *b as u8))
        .collect();
    for relleno in [0xec, 0x11].into_iter().cycle() {
        if datos.len() >= capacidad {
            break;
        }
        datos.push(relleno);
    }

    // Los últimos bloques llevan una palabra más; todo se intercala por columnas.
    let (corto, largos) = (capacidad / bloques, capacidad % bloques);
    let mut resto = datos.as_slice();
    let partes: Vec<(&[u8], Vec<u8>)> = (0..bloques)
        .map(|i| {
            let (bloque, sigue) = resto.split_at(corto + usize::from(i >= bloques - largos));
            resto = sigue;
            (bloque, correccion(bloque, ecc))
        })
        .collect();
    let mut salida = Vec::with_capacity(total);
    for i in 0..=corto {
        salida.extend(partes.iter().filter_map(|(d, _)| d.get(i)));
    }
    for i in 0..ecc {
        salida.extend(partes.iter().map(|(_, e)| e[i]));
    }
    salida
}

fn enmascara(mascara: usize, x: usize, y: usize) -> bool {
    match mascara {
        0 => (x + y) % 2 == 0,
        1 => y % 2 == 0,
        2 => x % 3 == 0,
        3 => (x + y) % 3 == 0,
        4 => (x / 3 + y / 2) % 2 == 0,
        5 => x * y % 2 + x * y % 3 == 0,
        6 => (x * y % 2 + x * y % 3) % 2 == 0,
        _ => ((x + y) % 2 + x * y % 3) % 2 == 0,
    }
}

impl Qr {
    /// `None` si el texto no cabe.
    pub fn nuevo(texto: &str) -> Option<Self> {
        let texto = texto.as_bytes();
        let version = (1..=10).find(|v| {
            let (total, ecc, bloques) = TABLA[v - 1];
            let cabecera = if *v < 10 { 12 } else { 20 };
            cabecera + texto.len() * 8 <= (total - ecc * bloques) * 8
        })?;
        let lado = version * 4 + 17;
        let mut qr = Self {
            lado,
            modulos: vec![false; lado * lado],
            fijos: vec![false; lado * lado],
        };
        qr.patrones(version);
        qr.datos(&palabras(texto, version));
        let mejor = (0..8).min_by_key(|m| {
            qr.mascara(*m);
            qr.formato(*m);
            let castigo = qr.castigo();
            qr.mascara(*m); // aplicarla dos veces la deshace
            castigo
        })?;
        qr.mascara(mejor);
        qr.formato(mejor);
        Some(qr)
    }

    pub fn oscuro(&self, x: usize, y: usize) -> bool {
        self.modulos[y * self.lado + x]
    }

    fn fijar(&mut self, x: usize, y: usize, oscuro: bool) {
        self.modulos[y * self.lado + x] = oscuro;
        self.fijos[y * self.lado + x] = true;
    }

    fn patrones(&mut self, version: usize) {
        let n = self.lado;
        for i in 0..n {
            self.fijar(6, i, i % 2 == 0);
            self.fijar(i, 6, i % 2 == 0);
        }
        for (cx, cy) in [(3, 3), (n as i32 - 4, 3), (3, n as i32 - 4)] {
            for dy in -4i32..=4 {
                for dx in -4i32..=4 {
                    let (x, y) = (cx + dx, cy + dy);
                    if (0..n as i32).contains(&x) && (0..n as i32).contains(&y) {
                        let distancia = dx.abs().max(dy.abs());
                        self.fijar(x as usize, y as usize, distancia != 2 && distancia != 4);
                    }
                }
            }
        }
        let centros = ALINEACION[version - 1];
        let ultimo = centros.len().saturating_sub(1);
        for (i, cx) in centros.iter().enumerate() {
            for (j, cy) in centros.iter().enumerate() {
                if [(0, 0), (0, ultimo), (ultimo, 0)].contains(&(i, j)) {
                    continue; // ahí están los tres ojos
                }
                for dy in 0..5usize {
                    for dx in 0..5usize {
                        let distancia = dx.abs_diff(2).max(dy.abs_diff(2));
                        self.fijar(cx + dx - 2, cy + dy - 2, distancia != 1);
                    }
                }
            }
        }
        self.formato(0); // reserva el sitio
        if version >= 7 {
            let mut resto = version;
            for _ in 0..12 {
                resto = (resto << 1) ^ ((resto >> 11) * 0x1f25);
            }
            let bits = version << 12 | resto;
            for i in 0..18 {
                let (a, b, oscuro) = (n - 11 + i % 3, i / 3, bits >> i & 1 == 1);
                self.fijar(a, b, oscuro);
                self.fijar(b, a, oscuro);
            }
        }
    }

    fn formato(&mut self, mascara: usize) {
        // El nivel M se codifica como 00.
        let mut resto = mascara;
        for _ in 0..10 {
            resto = (resto << 1) ^ ((resto >> 9) * 0x537);
        }
        let bits = (mascara << 10 | resto) ^ 0x5412;
        let bit = |i: usize| bits >> i & 1 == 1;
        let n = self.lado;
        for i in 0..6 {
            self.fijar(8, i, bit(i));
        }
        self.fijar(8, 7, bit(6));
        self.fijar(8, 8, bit(7));
        self.fijar(7, 8, bit(8));
        for i in 9..15 {
            self.fijar(14 - i, 8, bit(i));
        }
        for i in 0..8 {
            self.fijar(n - 1 - i, 8, bit(i));
        }
        for i in 8..15 {
            self.fijar(8, n - 15 + i, bit(i));
        }
        self.fijar(8, n - 8, true);
    }

    /// Coloca los bits en zigzag, de dos en dos columnas desde la derecha.
    fn datos(&mut self, palabras: &[u8]) {
        let n = self.lado;
        let mut bits = palabras
            .iter()
            .flat_map(|b| (0..8).rev().map(move |i| b >> i & 1 == 1));
        let columnas = (0..n).rev().filter(|x| *x != 6).collect::<Vec<_>>();
        for (par, columna) in columnas.chunks(2).enumerate() {
            for vertical in 0..n {
                let y = if par % 2 == 0 {
                    n - 1 - vertical
                } else {
                    vertical
                };
                for x in columna {
                    if !self.fijos[y * n + x] {
                        self.modulos[y * n + x] = bits.next().unwrap_or(false);
                    }
                }
            }
        }
    }

    fn mascara(&mut self, mascara: usize) {
        for y in 0..self.lado {
            for x in 0..self.lado {
                let i = y * self.lado + x;
                self.modulos[i] ^= !self.fijos[i] && enmascara(mascara, x, y);
            }
        }
    }

    /// Cuanto más bajo, más fácil de leer para la cámara.
    fn castigo(&self) -> usize {
        let n = self.lado;
        let mut total = 0;
        for transpuesto in [false, true] {
            let ver = |a: usize, b: usize| {
                if transpuesto {
                    self.oscuro(b, a)
                } else {
                    self.oscuro(a, b)
                }
            };
            for b in 0..n {
                let mut seguidos = 0;
                for a in 0..n {
                    seguidos = if a > 0 && ver(a, b) == ver(a - 1, b) {
                        seguidos + 1
                    } else {
                        1
                    };
                    total += match seguidos {
                        5 => 3,
                        6.. => 1,
                        _ => 0,
                    };
                    // Secuencias parecidas a un ojo confunden al lector.
                    if a + 11 <= n {
                        let patron = (0..11).fold(0, |p, i| p << 1 | usize::from(ver(a + i, b)));
                        if patron == 0b10111010000 || patron == 0b00001011101 {
                            total += 40;
                        }
                    }
                }
            }
        }
        for y in 1..n {
            for x in 1..n {
                let c = self.oscuro(x, y);
                if c == self.oscuro(x - 1, y)
                    && c == self.oscuro(x, y - 1)
                    && c == self.oscuro(x - 1, y - 1)
                {
                    total += 3;
                }
            }
        }
        let oscuros = self.modulos.iter().filter(|m| **m).count();
        total + (oscuros * 20).abs_diff(n * n * 10) / (n * n) * 10
    }

    /// Imagen en escala de grises con el margen blanco que pide la norma.
    pub fn pixeles(&self, escala: usize) -> (usize, Vec<u8>) {
        let ancho = (self.lado + 8) * escala;
        let pixel = |i: usize| {
            let (x, y) = (i % ancho / escala, i / ancho / escala);
            let dentro = (4..self.lado + 4).contains(&x) && (4..self.lado + 4).contains(&y);
            if dentro && self.oscuro(x - 4, y - 4) {
                0
            } else {
                255
            }
        };
        (ancho, (0..ancho * ancho).map(pixel).collect())
    }

    pub fn svg(&self) -> String {
        let lado = self.lado + 8;
        let trazos: String = (0..self.lado * self.lado)
            .filter(|i| self.modulos[*i])
            .map(|i| format!("M{} {}h1v1h-1z", i % self.lado + 4, i / self.lado + 4))
            .collect();
        format!(
            "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 {lado} {lado}\" shape-rendering=\"crispEdges\"><path fill=\"#fff\" d=\"M0 0h{lado}v{lado}H0z\"/><path d=\"{trazos}\"/></svg>"
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn error_correction_matches_the_published_example() {
        // «HELLO WORLD», versión 1-M: ejemplo conocido de la norma.
        let datos = [
            32, 91, 11, 120, 209, 114, 220, 77, 67, 64, 236, 17, 236, 17, 236, 17,
        ];
        let esperado = [196, 35, 39, 119, 235, 215, 231, 226, 93, 23];
        assert_eq!(correccion(&datos, 10), esperado);
    }

    #[test]
    fn sizes_grow_with_the_text_and_too_long_is_rejected() {
        assert_eq!(Qr::nuevo("hola").unwrap().lado, 21);
        assert_eq!(Qr::nuevo(&"a".repeat(84)).unwrap().lado, 37);
        assert_eq!(Qr::nuevo(&"a".repeat(213)).unwrap().lado, 57);
        assert!(Qr::nuevo(&"a".repeat(214)).is_none());
        let (ancho, pixeles) = Qr::nuevo("hola").unwrap().pixeles(3);
        assert_eq!((ancho, pixeles.len()), (87, 87 * 87));
        assert_eq!((pixeles[0], pixeles[(87 + 1) * 12]), (255, 0));
    }

    /// QR_SALIDA=carpeta: deja los códigos para leerlos con un decodificador aparte.
    #[test]
    #[ignore = "herramienta de comprobación"]
    fn dumps_codes_for_an_independent_reader() {
        let carpeta = std::env::var("QR_SALIDA").unwrap();
        for largo in 1..=213 {
            let texto: String = (0..largo)
                .map(|i| (33 + (i * 7 + largo) % 90) as u8 as char)
                .collect();
            let qr = Qr::nuevo(&texto).unwrap();
            let filas: Vec<String> = (0..qr.lado)
                .map(|y| {
                    (0..qr.lado)
                        .map(|x| if qr.oscuro(x, y) { '1' } else { '0' })
                        .collect()
                })
                .collect();
            std::fs::write(
                format!("{carpeta}/{largo}.txt"),
                format!("{texto}\n{}", filas.join("\n")),
            )
            .unwrap();
        }
    }
}
