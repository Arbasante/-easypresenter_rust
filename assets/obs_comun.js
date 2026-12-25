'use strict';
const $ = id => document.getElementById(id);
const nuevo = (etiqueta, props = {}, ...hijos) => { const e = Object.assign(document.createElement(etiqueta), props); e.append(...hijos); return e; };
const pausa = ms => new Promise(r => setTimeout(r, ms));
let memoria; try { memoria = localStorage; memoria.getItem('x'); } catch { memoria = {getItem:() => null, setItem() {}, removeItem() {}}; }

// La clave llega tras «#»: el navegador no la envía al servidor ni la deja en registros.
const clave = new URLSearchParams(location.hash.slice(1)).get('clave') || '';
let relojAviso;
function aviso(t) { $('aviso').textContent = t; $('aviso').hidden = false; clearTimeout(relojAviso); relojAviso = setTimeout(() => $('aviso').hidden = true, 4000); }

async function api(ruta, opciones = {}) {
  const r = await fetch(ruta, {cache:'no-store', ...opciones, headers:{...opciones.headers, 'X-Clave':clave}});
  if (r.status === 401) throw new Error('Este enlace no tiene la clave correcta. Cópialo otra vez desde ReadyShow.');
  if (!r.ok) throw new Error(await r.text() || 'Error ' + r.status);
  return r;
}
// Dos toques para lo que no tiene vuelta atrás.
function confirmar(boton, hacer) {
  if (boton.dataset.seguro) { delete boton.dataset.seguro; hacer(); return; }
  const antes = boton.textContent; boton.dataset.seguro = 1; boton.textContent = '¿Seguro? Toca otra vez';
  setTimeout(() => { if (boton.dataset.seguro) { delete boton.dataset.seguro; boton.textContent = antes; } }, 3000);
}

// ── Formularios de ajustes ───────────────────────────────────────
let fuentes = [], n = 0;
function formulario(caja, campos, valores, enviar, demora = 180) {
  const datos = Object.fromEntries(campos.map(([c]) => [c, structuredClone(valores[c])])); let espera;
  const cambio = () => { clearTimeout(espera); if (demora) espera = setTimeout(() => enviar(datos), demora); else enviar(datos); };
  caja.replaceChildren(...campos.flatMap(([campo, titulo, tipo, a, b, paso]) => {
    const id = 'c' + n++, etiqueta = nuevo('label', {htmlFor:id, textContent:titulo});
    let e, fin = [];
    if (tipo === 'lista') {
      e = nuevo('select', {id, className:'dos'}, ...(a || fuentes.map(f => [f, f])).map(([v, t]) => nuevo('option', {value:v, textContent:t})));
      e.value = datos[campo]; e.onchange = () => { datos[campo] = e.value; cambio(); };
    } else if (tipo === 'si') {
      e = nuevo('input', {id, type:'checkbox', className:'dos', checked:datos[campo]}); e.onchange = () => { datos[campo] = e.checked; cambio(); };
    } else if (tipo === 'color') {
      e = nuevo('input', {id, type:'color', className:'dos', value:datos[campo]}); e.oninput = () => { datos[campo] = e.value; cambio(); };
    } else if (tipo === 'texto') {
      e = nuevo('input', {id, className:'dos', maxLength:a, value:datos[campo]}); e.oninput = () => { datos[campo] = e.value; cambio(); };
    } else {
      const o = nuevo('output', {textContent:+(+datos[campo]).toFixed(2)}); fin = [o];
      e = nuevo('input', {id, type:'range', min:a, max:b, step:paso}); e.value = datos[campo];
      e.oninput = () => { datos[campo] = +e.value; o.textContent = e.value; cambio(); };
    }
    return [etiqueta, e, ...fin];
  }));
}
const POS = [['abajo','Abajo'],['arriba','Arriba'],['izquierda','Lateral izquierdo'],['derecha','Lateral derecho']];
const CAMPOS = {
  banner:[['posicion','Posición','lista',POS],['alto','Alto (abajo/arriba)','num',8,60,1],['ancho','Ancho (lateral)','num',15,70,1],['margen','Separación','num',0,30,1],
    ['color_fondo','Fondo','color'],['opacidad','Opacidad','num',0,1,.05],['difuminado','Difuminar borde','si'],['fuente','Letra','lista'],['tamano','Tamaño máximo','num',16,200,2],
    ['negrita','Negrita','si'],['mayusculas','Mayúsculas','si'],['color_texto','Color del texto','color'],['color_referencia','Color de la cita','color'],
    ['animacion','Entrada','lista',[['subir','Deslizar'],['fundido','Fundido'],['barrido','Barrido']]],['transicion_ms','Duración (ms)','num',0,2000,50]],
  cuenta:[['minutos','Minutos','num',1,60,1],['etiqueta','Texto','texto',100],['color','Color','color'],['tamano','Tamaño','num',20,400,5],['x','Horizontal','num',0,100,1],['y','Vertical','num',0,100,1]],
  cortinilla:[['con_escenas','Usar al cambiar de escena','si'],['estilo','Estilo','lista',[['barrido','Barrido'],['cortina','Cortina'],['circulo','Círculo'],['persianas','Persianas'],['fundido','Fundido']]],
    ['texto','Texto','texto',100],['color_texto','Color del texto','color'],['color1','Color 1','color'],['color2','Color 2','color'],['entrada_ms','Entrada (ms)','num',100,3000,50],['salida_ms','Salida (ms)','num',100,3000,50]],
  rotulo:[['nombre','Nombre','texto',40],['texto_defecto','Texto por defecto','texto',200],['segundos','Volver tras (s)','num',0,300,5],['x','Horizontal','num',0,95,1],['y','Vertical','num',0,95,1],['tamano','Tamaño','num',10,200,2],
    ['fuente','Letra','lista'],['negrita','Negrita','si'],['color','Texto','color'],['color_fondo','Fondo','color'],['opacidad','Opacidad','num',0,1,.05]],
};

function elegir(tipos, usar) { const a = $('archivo'); a.accept = tipos; a.value = ''; a.onchange = () => a.files[0] && usar(a.files[0]); a.click(); }

async function mostrarQr(imagen) {
  const u = URL.createObjectURL(await (await api('/api/qr')).blob());
  if (imagen.src) URL.revokeObjectURL(imagen.src);
  imagen.src = u;
}
