'use strict';

const KEY = 'cardash.cfg';
const DEF = { owner:'tiagoclima', repo:'mbhandler_log', branch:'main', dataDir:'data', token:'' };
const STALE_HOURS = 3;
const REFRESH_MS = 5 * 60 * 1000;
const PALETTE = ['#00adef', '#c9ced4', '#f2b84b', '#7bd389'];
const ODO_RE = /^odometer(_\d{4})?\.json$/;
const STATS_RE = /^odo_stats(_\d{4})?\.json$/;
const LOG_FILE = 'odo_upd_log.json';
const MON = ['Jan','Feb','Mar','Apr','May','Jun','Jul','Aug','Sep','Oct','Nov','Dec'];
const MON_LONG = ['January','February','March','April','May','June','July','August','September','October','November','December'];
const SUB = { trends:'Distance', calendar:'Samples', years:'History' };
const EMPTY = { km:0, odo_end:null, samples:[] };

const $ = s => document.querySelector(s);
const $$ = s => [...document.querySelectorAll(s)];
const p2 = n => String(n).padStart(2, '0');
const fmt = n => Math.round(n).toString().replace(/\B(?=(\d{3})+(?!\d))/g, ' ');
function niceScale(lo, hi, n = 3) {
  if (hi <= lo) hi = lo + n;
  const raw = (hi - lo) / n, mag = Math.pow(10, Math.floor(Math.log10(raw))), f = raw / mag;
  const step = Math.max(1, Math.ceil((f <= 1 ? 1 : f <= 2 ? 2 : f <= 2.5 ? 2.5 : f <= 5 ? 5 : 10) * mag));
  const a = Math.floor(lo / step) * step;
  const k = Math.max(n, Math.ceil((hi - a) / step));
  return { lo: a, hi: a + k * step, n: k };
}
const esc = s => String(s).replace(/[&<>"']/g, c => ({ '&':'&amp;', '<':'&lt;', '>':'&gt;', '"':'&quot;', "'":'&#39;' }[c]));
const isDate = s => typeof s === 'string' && /^\d{4}-\d{2}-\d{2}$/.test(s) && !Number.isNaN(Date.parse(s));
const addDays = (ds, n) => new Date(Date.parse(ds) + n * 864e5).toISOString().slice(0, 10);
const dow = ds => (new Date(Date.parse(ds)).getUTCDay() + 6) % 7;
const monStart = ds => addDays(ds, -dow(ds));
const LISBON_FMT = new Intl.DateTimeFormat('en-GB', { timeZone:'Europe/Lisbon', year:'numeric', month:'2-digit', day:'2-digit', hour:'2-digit', minute:'2-digit', hourCycle:'h23' });
const lisbon = d => { const o = {}; for (const p of LISBON_FMT.formatToParts(d)) o[p.type] = p.value; return { ds:`${o.year}-${o.month}-${o.day}`, hm:`${o.hour}:${o.minute}`, min:+o.hour * 60 + +o.minute }; };
const momentToLisbon = m => lisbon(new Date(Date.parse(m.replace(' ', 'T') + 'Z')));
const todayLisbon = () => lisbon(new Date()).ds;
const fmtShort = ds => new Date(Date.parse(ds)).toLocaleDateString('en-GB', { day:'numeric', month:'short', timeZone:'UTC' });
const fmtDay = ds => new Date(Date.parse(ds)).toLocaleDateString('en-GB', { weekday:'short', day:'numeric', month:'short', year:'numeric', timeZone:'UTC' });
const rangeDates = (a, b) => { const out = []; for (let d = a; d <= b; d = addDays(d, 1)) out.push(d); return out; };
const icon = id => `<svg><use href="#${id}"/></svg>`;

let TODAY = todayLisbon();
let LOADED = false;
let ERROR = null;
let SYNC_MS = null;
let SYNC_TEXT = '';
let CARS = [];
let DAYS = {};
let ODO = {};
let LATEST = {};
let HAS_SOC = {};
let YEAR_FILES = {};
let MIN_YEAR = +TODAY.slice(0, 4);
let MAX_YEAR = +TODAY.slice(0, 4);
let FIRST = TODAY;
let scrollDetail = false;
let scrollFlag = false;
let loading = false;

const S = { screen:'home', period:'month', anchor:TODAY, cars:'all', kind:'bars', selDay:null,
  calYear:+TODAY.slice(0, 4), calCars:'all', calSel:null };

const clampYear = y => Math.min(MAX_YEAR, Math.max(MIN_YEAR, y));
const colorOf = p => (CARS.find(c => c.plate === p) || { hex:'#8a9096' }).hex;
const carList = v => v === 'all' ? CARS : CARS.filter(c => c.plate === v);
const dayRec = (p, ds) => (DAYS[p] && DAYS[p][ds]) || EMPTY;
const sumKm = (p, dates) => dates.reduce((a, d) => a + dayRec(p, d).km, 0);
const samplesIn = (p, dates) => dates.reduce((a, d) => a + dayRec(p, d).samples.length, 0);
const activeIn = (p, dates) => dates.filter(d => dayRec(p, d).samples.length).length;

function odoOnOrBefore(p, ds) {
  const arr = ODO[p] || [];
  for (let i = arr.length - 1; i >= 0; i--) if (arr[i][0] <= ds) return arr[i][1];
  return null;
}

function socText(p) {
  if (!HAS_SOC[p]) return 'N/A';
  const last = LATEST[p];
  return last && last.soc != null ? last.soc + '%' : '-';
}

function periodRange(period, anchor) {
  if (period === 'week') { const s = monStart(anchor); return [s, addDays(s, 6)]; }
  if (period === 'month') {
    const [y, m] = anchor.split('-').map(Number);
    return [`${y}-${p2(m)}-01`, `${y}-${p2(m)}-${p2(new Date(Date.UTC(y, m, 0)).getUTCDate())}`];
  }
  const y = anchor.slice(0, 4);
  return [`${y}-01-01`, `${y}-12-31`];
}

function buckets(period, anchor) {
  if (period === 'week') {
    const s = monStart(anchor);
    return Array.from({ length:7 }, (_, i) => ({ label:'MTWTFSS'[i], dates:[addDays(s, i)] }));
  }
  if (period === 'month') {
    const [y, m] = anchor.split('-').map(Number);
    const n = new Date(Date.UTC(y, m, 0)).getUTCDate();
    return Array.from({ length:n }, (_, i) => ({ label:String(i + 1), dates:[`${y}-${p2(m)}-${p2(i + 1)}`] }));
  }
  const y = anchor.slice(0, 4);
  return Array.from({ length:12 }, (_, i) => {
    const m = i + 1, n = new Date(Date.UTC(+y, m, 0)).getUTCDate();
    return { label:MON[i], dates:Array.from({ length:n }, (_, j) => `${y}-${p2(m)}-${p2(j + 1)}`) };
  });
}

function periodLabel() {
  if (S.period === 'week') { const [s, e] = periodRange('week', S.anchor); return `${fmtShort(s)} – ${fmtShort(e)}`; }
  if (S.period === 'month') { const [y, m] = S.anchor.split('-').map(Number); return new Date(Date.UTC(y, m - 1, 1)).toLocaleDateString('en-GB', { month:'long', year:'numeric', timeZone:'UTC' }); }
  return S.anchor.slice(0, 4);
}

function spark(vals, color) {
  const W = 200, H = 34, max = Math.max(1, ...vals), bw = W / vals.length;
  return `<svg viewBox="0 0 ${W} ${H}" preserveAspectRatio="none">` + vals.map((v, i) => {
    const h = v ? Math.max(2, (H - 2) * v / max) : 1;
    return `<rect x="${(i * bw + bw * .2).toFixed(1)}" y="${(H - h).toFixed(1)}" width="${(bw * .6).toFixed(1)}" height="${h.toFixed(1)}" fill="${v ? color : '#25282c'}"/>`;
  }).join('') + '</svg>';
}

function barSVG(B, vals, colors, show, selDay) {
  const W = 340, H = 190, p = { l:30, r:6, t:10, b:22 };
  const n = B.length, ih = H - p.t - p.b, gw = (W - p.l - p.r) / n;
  const sc = niceScale(0, Math.max(1, ...vals.flat())), max = sc.hi;
  const k = vals.length, bw = Math.max(2, gw * .78 / Math.max(1, k));
  let g = '';
  for (let i = 0; i <= sc.n; i++) {
    const y = p.t + ih * i / sc.n;
    g += `<line class="grid" x1="${p.l}" x2="${W - p.r}" y1="${y}" y2="${y}"/><text class="ax" x="${p.l - 5}" y="${y + 3}" text-anchor="end">${fmt(max * (1 - i / sc.n))}</text>`;
  }
  for (let i = 0; i < n; i++) {
    const x0 = p.l + i * gw + (gw - bw * k) / 2;
    const isSel = selDay && B[i].dates.includes(selDay);
    vals.forEach((series, c) => {
      const v = series[i], h = ih * v / max, x = x0 + c * bw;
      g += `<rect class="bar" x="${x.toFixed(1)}" y="${(p.t + ih - h).toFixed(1)}" width="${(bw - 1).toFixed(1)}" height="${(v ? Math.max(h, 1.5) : 0).toFixed(1)}" rx="2" fill="${colors[c]}"${isSel ? ' stroke="#fff"' : ''}/>`;
    });
    if (show(i)) g += `<text class="ax" x="${(p.l + i * gw + gw / 2).toFixed(1)}" y="${H - 6}" text-anchor="middle">${B[i].label}</text>`;
  }
  for (let i = 0; i < n; i++) g += `<rect class="hit" data-act="bar" data-i="${i}" x="${(p.l + i * gw).toFixed(1)}" y="${p.t}" width="${gw.toFixed(1)}" height="${ih}" fill="transparent"/>`;
  return `<svg viewBox="0 0 ${W} ${H}">${g}</svg>`;
}

function lineSVG(series, { x0, x1, xl }) {
  const W = 340, H = 190, p = { l:44, r:8, t:10, b:22 };
  const all = series.flatMap(s => s.pts);
  if (!all.length) return '<div class="empty">No records in this period</div>';
  const sc = niceScale(Math.min(...all.map(q => q[1])), Math.max(...all.map(q => q[1])));
  const { lo, hi, n } = sc;
  const X = x => p.l + (x - x0) / ((x1 - x0) || 1) * (W - p.l - p.r);
  const Y = y => p.t + (1 - (y - lo) / (hi - lo)) * (H - p.t - p.b);
  let g = '';
  for (let i = 0; i <= n; i++) {
    const yy = p.t + (H - p.t - p.b) * i / n;
    g += `<line class="grid" x1="${p.l}" x2="${W - p.r}" y1="${yy}" y2="${yy}"/><text class="ax" x="${p.l - 5}" y="${yy + 3}" text-anchor="end">${fmt(hi - (hi - lo) * i / n)}</text>`;
  }
  g += xl.map(t => `<text class="ax" x="${X(t.x).toFixed(1)}" y="${H - 6}" text-anchor="middle">${t.label}</text>`).join('');
  for (const s of series) {
    if (!s.pts.length) continue;
    if (s.pts.length > 1) g += `<path d="${s.pts.map((q, i) => (i ? 'L' : 'M') + X(q[0]).toFixed(1) + ' ' + Y(q[1]).toFixed(1)).join('')}" fill="none" stroke="${s.color}" stroke-width="2" stroke-linejoin="round" stroke-linecap="round"/>`;
    const r = s.pts.length === 1 ? 4 : 2.6;
    if (s.pts.length <= 40) g += s.pts.map(q => `<circle cx="${X(q[0]).toFixed(1)}" cy="${Y(q[1]).toFixed(1)}" r="${r}" fill="${s.color}"/>`).join('');
  }
  return `<svg viewBox="0 0 ${W} ${H}">${g}</svg>`;
}

function zoomAxis(samples) {
  const mins = samples.map(s => s.min);
  let x0 = Math.max(0, Math.floor((Math.min(...mins) - 30) / 60) * 60);
  let x1 = Math.min(1440, Math.ceil((Math.max(...mins) + 30) / 60) * 60);
  if (x1 - x0 < 120) { x1 = Math.min(1440, x0 + 120); x0 = Math.max(0, x1 - 120); }
  const step = (x1 - x0) > 360 ? 120 : 60;
  const xl = [];
  for (let m = Math.ceil(x0 / step) * step; m <= x1; m += step) xl.push({ x:m, label:m / 60 + 'h' });
  return { x0, x1, xl };
}

function lineSeries(p, B, color) {
  const before = odoOnOrBefore(p, addDays(B[0].dates[0], -1));
  const raw = [];
  B.forEach((b, i) => {
    if (b.dates[0] > TODAY) return;
    const end = b.dates.at(-1) > TODAY ? TODAY : b.dates.at(-1);
    const o = odoOnOrBefore(p, end);
    if (o != null) raw.push([i, o]);
  });
  const base = before ?? (raw[0] ? raw[0][1] : 0);
  return { color, pts: raw.map(([i, o]) => [i, o - base]) };
}

function dayDetail(ds, plates) {
  const body = plates.map(p => {
    const c = CARS.find(x => x.plate === p), d = dayRec(p, ds);
    const zoom = d.samples.length
      ? lineSVG([{ color:c.hex, pts:d.samples.map(s => [s.min, s.odo]) }], zoomAxis(d.samples))
      : '<div class="empty">No samples this day</div>';
    const rows = d.samples.map(s => `<tr><td>${s.t}</td><td>${fmt(s.odo)}</td><td>${s.fuel != null ? s.fuel + '%' : '—'}</td><td>${s.soc != null ? s.soc + '%' : '—'}</td></tr>`).join('');
    return `<div class="dcar"><div class="dsum"><span class="dot" style="background:${c.hex}"></span><b>${esc(p)}</b>${fmt(d.km)} km · ${d.samples.length} samples</div>${zoom}` +
      (d.samples.length ? `<table><thead><tr><th>Time (Lisbon)</th><th>Odometer</th><th>Tank</th><th>SOC</th></tr></thead><tbody>${rows}</tbody></table>` : '') + '</div>';
  }).join('');
  return `<div class="panel detail"><div class="dhead"><b style="font-weight:400">${fmtDay(ds)}</b><button class="iconbtn sm" data-act="closeday" aria-label="Close day">${icon('i-close')}</button></div>${body}</div>`;
}

function carSeg(act, current) {
  const btn = (v, label) => `<button data-act="${act}" data-v="${esc(v)}" class="${current === v ? 'on' : ''}">${esc(label)}</button>`;
  return btn('all', 'Both') + CARS.map(c => btn(c.plate, c.plate)).join('');
}

function renderHome() {
  const box = $('#home');
  if (!LOADED) { box.innerHTML = '<div class="empty">Loading data…</div>'; return; }
  if (!CARS.length) { box.innerHTML = '<div class="empty">No odometer data found yet. Check Settings.</div>'; return; }
  box.innerHTML = CARS.map(c => {
    const p = c.plate, d = dayRec(p, TODAY), last = LATEST[p];
    const last7 = rangeDates(addDays(TODAY, -6), TODAY);
    const fuel = last && last.fuel != null ? last.fuel + '%' : '—';
    const upd = last ? momentToLisbon(last.moment) : null;
    return `<article class="car" role="button" tabindex="0" data-act="car" data-v="${esc(p)}">
      <div class="car-top"><div><div class="plate">${esc(p)}</div><div class="model">${esc(c.model)}</div></div>${upd ? `<div class="upd-car">Updated ${upd.ds} ${upd.hm}</div>` : ''}</div>
      <div class="car-mid">
        <div><div class="odo">${last ? fmt(last.odo) : '—'}<small>KM</small></div><div class="sub7">${fmt(sumKm(p, last7))} km in last 7 days</div></div>
        <img alt="" src="./images/${encodeURIComponent(p)}_s.png">
      </div>
      <div class="chips">
        <div class="chip"><span>Today</span><b class="acc">+${fmt(d.km)} km</b></div>
        <div class="chip"><span>Week km</span><b>${fmt(sumKm(p, rangeDates(monStart(TODAY), TODAY)))}</b></div>
        <div class="chip"><span>Month km</span><b>${fmt(sumKm(p, rangeDates(TODAY.slice(0, 8) + '01', TODAY)))}</b></div>
      </div>
      <div class="chips">
        <div class="chip"><span>Samples</span><b>${d.samples.length}</b></div>
        <div class="chip"><span>Fuel</span><b>${fuel}</b></div>
        <div class="chip"><span>SOC</span><b>${socText(p)}</b></div>
      </div>
      <div class="spark">${spark(last7.map(ds => dayRec(p, ds).km), c.hex)}<div class="dlab">${last7.map(ds => `<span>${'MTWTFSS'[dow(ds)]}</span>`).join('')}</div></div>
    </article>`;
  }).join('');
  $$('#home img').forEach(img => img.addEventListener('error', () => img.remove()));
}

function renderTrends() {
  const cars = carList(S.cars), plates = cars.map(c => c.plate);
  const B = buckets(S.period, S.anchor);
  const show = S.period === 'month' ? i => i === 0 || (i + 1) % 5 === 0 : () => true;
  $('#plabel').textContent = periodLabel();
  $('#seg-cars').innerHTML = carSeg('cars', S.cars);
  $('#legend').innerHTML = cars.map(c => `<span><i class="dot" style="background:${c.hex}"></i>${esc(c.plate)}</span>`).join('');
  if (S.kind === 'bars') {
    const vals = plates.map(p => B.map(b => sumKm(p, b.dates)));
    $('#chart').innerHTML = barSVG(B, vals, cars.map(c => c.hex), show, S.selDay);
  } else {
    const series = cars.map(c => lineSeries(c.plate, B, c.hex));
    $('#chart').innerHTML = lineSVG(series, { x0:0, x1:B.length - 1, xl:B.map((b, i) => ({ x:i, label:b.label })).filter((_, i) => show(i)) });
  }
  const dates = B.flatMap(b => b.dates);
  const totalKm = plates.reduce((s, p) => s + sumKm(p, dates), 0);
  const samples = plates.reduce((s, p) => s + samplesIn(p, dates), 0);
  const activeDays = dates.filter(d => plates.some(p => dayRec(p, d).samples.length)).length;
  let best = { km:0, ds:null };
  for (const d of dates) for (const p of plates) { const k = dayRec(p, d).km; if (k > best.km) best = { km:k, ds:d }; }
  $('#kpis').innerHTML = `<div class="kpi"><span>Km</span><b>${fmt(totalKm)}</b></div>` +
    `<div class="kpi"><span>Days w/ data</span><b>${activeDays}</b></div>` +
    `<div class="kpi"><span>Samples</span><b>${fmt(samples)}</b></div>` +
    `<div class="kpi"><span>Best day</span><b>${best.ds ? fmt(best.km) + ' km' : '—'}</b></div>`;
  $('#detail').innerHTML = S.selDay && S.period !== 'year' ? dayDetail(S.selDay, plates) : '';
  if (scrollDetail && S.selDay) { scrollDetail = false; $('#detail').scrollIntoView({ behavior:'smooth', block:'start' }); }
  $$('#seg-period button').forEach(b => b.classList.toggle('on', b.dataset.v === S.period));
  $$('#seg-kind button').forEach(b => b.classList.toggle('on', b.dataset.v === S.kind));
}

function renderCal() {
  const y = S.calYear, cars = carList(S.calCars), plates = cars.map(c => c.plate);
  $('#calyear').textContent = y;
  $('#seg-calcars').innerHTML = carSeg('calcars', S.calCars);
  $('#calinfo').innerHTML = S.calSel
    ? `<div class="cinfo"><b style="font-weight:400">${fmtDay(S.calSel)}</b></div>` +
      cars.map(c => { const d = dayRec(c.plate, S.calSel); return `<div class="drow"><span class="dot" style="background:${c.hex}"></span>${esc(c.plate)}<b>${d.samples.length} samples</b><span>${fmt(d.km)} km</span></div>`; }).join('') +
      `<button class="ctl" data-act="openday" data-v="${S.calSel}">See samples</button>`
    : '<div class="muted">Tap a day to see its samples and km</div>';
  const lvl = n => n === 0 ? 0 : n <= 2 ? 1 : n <= 5 ? 2 : n <= 9 ? 3 : 4;
  $('#months').innerHTML = Array.from({ length:12 }, (_, mi) => {
    const m = mi + 1, n = new Date(Date.UTC(y, m, 0)).getUTCDate();
    const off = dow(`${y}-${p2(m)}-01`);
    let total = 0, cells = '';
    for (let k = 0; k < off; k++) cells += '<span></span>';
    for (let dd = 1; dd <= n; dd++) {
      const ds = `${y}-${p2(m)}-${p2(dd)}`;
      if (ds > TODAY) { cells += `<span class="d fut">${dd}</span>`; continue; }
      const cnt = plates.reduce((s, p) => s + dayRec(p, ds).samples.length, 0);
      total += cnt;
      cells += `<button class="d l${lvl(cnt)}${ds === S.calSel ? ' sel' : ''}" data-act="day" data-v="${ds}" aria-label="${ds}: ${cnt} samples">${dd}</button>`;
    }
    return `<div class="month" id="m-${y}-${p2(m)}"><div class="mh"><b style="font-weight:400">${MON_LONG[mi]}</b><span>${fmt(total)} samples</span></div>` +
      `<div class="wk">${'MTWTFSS'.split('').map(x => `<span>${x}</span>`).join('')}</div><div class="days">${cells}</div></div>`;
  }).join('');
  if (scrollFlag) {
    scrollFlag = false;
    const cur = document.getElementById(`m-${TODAY.slice(0, 7)}`);
    if (cur) cur.scrollIntoView({ block:'start' });
  }
}

function renderYears() {
  if (!LOADED || !CARS.length) { $('#years').innerHTML = '<div class="empty">No data yet.</div>'; return; }
  const years = [];
  for (let y = MAX_YEAR; y >= MIN_YEAR; y--) years.push(y);
  $('#years').innerHTML = years.map(y => {
    const B = buckets('year', `${y}-01-01`), dates = B.flatMap(b => b.dates);
    const monthly = B.map(b => CARS.reduce((s, c) => s + sumKm(c.plate, b.dates), 0));
    const rows = CARS.map(c => `<div class="yrow"><span class="yp">${esc(c.plate)}</span><span></span><b>${fmt(sumKm(c.plate, dates))} km</b><span>${fmt(samplesIn(c.plate, dates))} samples · ${activeIn(c.plate, dates)} days</span></div>`).join('');
    const files = [...(YEAR_FILES[y] || [])].sort();
    return `<article class="yr" role="button" tabindex="0" data-act="year" data-v="${y}">
      <div class="yr-top"><b>${y}</b><span class="pill">${files.length ? esc(files.join(' · ')) : 'no file'}</span></div>
      ${rows}
      <div class="spark tall">${spark(monthly, '#00adef')}</div>
      <div class="mlbl"><span>Jan</span><span>Jun</span><span>Dec</span></div>
    </article>`;
  }).join('');
}

function render() {
  $$('.scr').forEach(s => s.hidden = true);
  $('#s-' + S.screen).hidden = false;
  $('#main').classList.toggle('fit', S.screen === 'home');
  $$('#nav button').forEach(b => b.classList.toggle('on', b.dataset.v === S.screen));
  $('#sub').textContent = S.screen === 'home' ? 'Today · ' + fmtShort(TODAY) : SUB[S.screen];
  ({ home:renderHome, trends:renderTrends, calendar:renderCal, years:renderYears })[S.screen]();
}

function renderBanner() {
  const msgs = [];
  if (ERROR) msgs.push(`Could not load data: ${ERROR}. Check Settings (token, repo, branch, folder).`);
  if (SYNC_MS != null && Date.now() - SYNC_MS > STALE_HOURS * 36e5) msgs.push(`Data may be stale: last script run ${SYNC_TEXT} (Lisbon time).`);
  $('#banner').hidden = !msgs.length;
  $('#banner').textContent = msgs.join(' ');
}

function buildHash() {
  const q = new URLSearchParams();
  if (S.screen === 'trends') {
    q.set('p', S.period); q.set('a', S.anchor); q.set('c', S.cars); q.set('k', S.kind);
    if (S.selDay && S.period !== 'year') q.set('d', S.selDay);
    return '#/trends?' + q;
  }
  if (S.screen === 'calendar') {
    q.set('y', S.calYear); q.set('c', S.calCars);
    if (S.calSel) q.set('d', S.calSel);
    return '#/samples?' + q;
  }
  if (S.screen === 'years') return '#/history';
  return '#/home';
}

function readHash() {
  const [path = '', qs = ''] = location.hash.replace(/^#\/?/, '').split('?');
  const q = new URLSearchParams(qs);
  S.screen = { trends:'trends', samples:'calendar', history:'years' }[path] || 'home';
  if (S.screen === 'trends') {
    const p = q.get('p');
    S.period = ['week', 'month', 'year'].includes(p) ? p : 'month';
    S.anchor = isDate(q.get('a')) ? q.get('a') : TODAY;
    S.cars = q.get('c') || 'all';
    S.kind = q.get('k') === 'line' ? 'line' : 'bars';
    const d = q.get('d');
    S.selDay = isDate(d) && S.period !== 'year' ? d : null;
  } else if (S.screen === 'calendar') {
    const y = parseInt(q.get('y'), 10);
    if (!q.has('y')) scrollFlag = true;
    S.calYear = clampYear(Number.isFinite(y) ? y : +TODAY.slice(0, 4));
    S.calCars = q.get('c') || 'all';
    const d = q.get('d');
    S.calSel = isDate(d) ? d : null;
  }
}

function commit() {
  const h = buildHash();
  if (location.hash !== h) location.hash = h;
  else render();
}

function go(screen) {
  S.screen = screen;
  if (screen === 'calendar') { S.calYear = +TODAY.slice(0, 4); S.calSel = null; scrollFlag = true; }
  $('#main').scrollTop = 0;
  commit();
}

function stepTrend(dir) {
  const [y, m, d] = S.anchor.split('-').map(Number);
  let next;
  if (S.period === 'week') next = addDays(S.anchor, 7 * dir);
  else if (S.period === 'month') next = new Date(Date.UTC(y, m - 1 + dir, 1)).toISOString().slice(0, 10);
  else next = `${y + dir}-${p2(m)}-${p2(d)}`;
  const [s, e] = periodRange(S.period, next);
  if (s <= TODAY && e >= FIRST) S.anchor = next;
  S.selDay = null;
}

document.addEventListener('click', e => {
  const t = e.target.closest('[data-act]');
  if (!t) return;
  const a = t.dataset.act, v = t.dataset.v;
  switch (a) {
    case 'nav': go(v); return;
    case 'car': S.cars = v; S.period = 'week'; S.anchor = TODAY; S.selDay = null; go('trends'); return;
    case 'year': S.period = 'year'; S.anchor = `${v}-01-01`; S.selDay = null; go('trends'); return;
    case 'openday': S.period = 'week'; S.anchor = v; S.selDay = v; go('trends'); return;
    case 'gear': openSettings(); return;
    case 'closesheet': $('#sheet').hidden = true; return;
    case 'period': S.period = v; S.selDay = null; break;
    case 'step': stepTrend(+v); break;
    case 'cars': S.cars = v; break;
    case 'kind': S.kind = v; break;
    case 'bar': {
      const B = buckets(S.period, S.anchor), i = +t.dataset.i;
      if (S.period === 'year') { S.period = 'month'; S.anchor = B[i].dates[0]; S.selDay = null; }
      else { S.selDay = B[i].dates[0]; scrollDetail = true; }
      break;
    }
    case 'closeday': S.selDay = null; break;
    case 'calyear': S.calYear = clampYear(S.calYear + +v); S.calSel = null; break;
    case 'calcars': S.calCars = v; break;
    case 'day': S.calSel = S.calSel === v ? null : v; break;
    default: return;
  }
  commit();
});

document.addEventListener('keydown', e => {
  if (e.key === 'Enter' && e.target.dataset && e.target.dataset.act) e.target.click();
});

function getCfg() {
  try { return { ...DEF, ...(JSON.parse(localStorage.getItem(KEY)) || {}) }; }
  catch { return { ...DEF }; }
}

function openSettings() {
  const cfg = getCfg(), form = $('#cfg');
  for (const k of Object.keys(DEF)) if (form.elements[k]) form.elements[k].value = cfg[k] ?? '';
  $('#cfgstatus').textContent = '';
  $('#sheet').hidden = false;
}

$('#cfg').addEventListener('submit', e => {
  e.preventDefault();
  const v = Object.fromEntries([...new FormData(e.target)].map(([k, x]) => [k, String(x).trim()]));
  localStorage.setItem(KEY, JSON.stringify({ ...DEF, ...v }));
  $('#sheet').hidden = true;
  load();
});
$('#sheet').addEventListener('click', e => { if (e.target.id === 'sheet') $('#sheet').hidden = true; });

async function gh(cfg, path, accept) {
  const url = `https://api.github.com/repos/${encodeURIComponent(cfg.owner)}/${encodeURIComponent(cfg.repo)}/contents/` +
    path.split('/').map(encodeURIComponent).join('/') + `?ref=${encodeURIComponent(cfg.branch)}`;
  const headers = { Accept: accept };
  if (cfg.token) headers.Authorization = 'Bearer ' + cfg.token;
  const r = await fetch(url, { cache:'no-store', headers });
  if (!r.ok) {
    const why = r.status === 401 ? 'token rejected or expired'
      : r.status === 404 ? 'repo, branch or folder not found, or token lacks access'
      : 'request failed';
    throw new Error(r.status + ': ' + why);
  }
  return r.json();
}

function buildModel(odoFiles, statsFiles, log) {
  const order = new Set(), seen = new Map(), rows = [], yearFiles = {}, years = new Set();
  DAYS = {};
  for (const { name, data } of odoFiles) {
    for (const r of data) {
      if (!r || !r.licensePlate || typeof r.moment !== 'string' || typeof r.odometer !== 'number') continue;
      order.add(r.licensePlate);
      const key = r.licensePlate + '|' + r.moment;
      const lz = momentToLisbon(r.moment), ds = lz.ds, yr = +ds.slice(0, 4);
      years.add(yr);
      (yearFiles[yr] ||= new Set()).add(name);
      const row = {
        plate: r.licensePlate, moment: r.moment, ds,
        min: lz.min, hm: lz.hm,
        odo: r.odometer,
        fuel: typeof r.tankLevelPercent === 'number' ? r.tankLevelPercent : null,
        soc: typeof r.soc === 'number' && r.soc >= 0 ? r.soc : null,
        model: r.model || ''
      };
      // same plate+moment can appear more than once; the last one written wins
      if (seen.has(key)) rows[seen.get(key)] = row;
      else { seen.set(key, rows.length); rows.push(row); }
    }
  }
  rows.sort((a, b) => a.moment < b.moment ? -1 : a.moment > b.moment ? 1 : 0);

  const dayOf = (p, ds) => ((DAYS[p] ||= {})[ds] ||= { km:0, odo_end:null, samples:[] });
  for (const r of rows) dayOf(r.plate, r.ds).samples.push({ t:r.hm, min:r.min, odo:r.odo, fuel:r.fuel, soc:r.soc });
  for (const { data } of statsFiles) {
    for (const r of data) {
      if (!r || !r.licensePlate || !r.date_txt) continue;
      order.add(r.licensePlate);
      years.add(+r.date_txt.slice(0, 4));
      // odo_stats day keys are UTC dates; samples are bucketed by Lisbon date
      const d = dayOf(r.licensePlate, r.date_txt);
      d.km = Number(r.distance) || 0;
      d.odo_end = typeof r.odometer === 'number' ? r.odometer : null;
    }
  }

  const latest = {}, hasSoc = {}, odo = {};
  for (const r of rows) { latest[r.plate] = r; if (r.soc != null) hasSoc[r.plate] = true; }
  for (const p of Object.keys(DAYS)) {
    odo[p] = Object.keys(DAYS[p]).filter(ds => DAYS[p][ds].odo_end != null).sort()
      .map(ds => [ds, DAYS[p][ds].odo_end]);
  }
  CARS = [...order].map((plate, i) => ({ plate, model: latest[plate] ? latest[plate].model : '', hex: PALETTE[i % PALETTE.length] }));
  LATEST = latest;
  HAS_SOC = hasSoc;
  ODO = odo;
  YEAR_FILES = yearFiles;

  const ys = [...years];
  MIN_YEAR = ys.length ? Math.min(...ys) : +TODAY.slice(0, 4);
  MAX_YEAR = ys.length ? Math.max(...ys) : +TODAY.slice(0, 4);
  FIRST = Object.values(DAYS).flatMap(Object.keys).sort()[0] || TODAY;

  if (log && typeof log.moment === 'string') {
    SYNC_TEXT = `${momentToLisbon(log.moment).ds} ${momentToLisbon(log.moment).hm}`;
    SYNC_MS = Date.parse(log.moment.replace(' ', 'T') + 'Z');
  } else {
    SYNC_MS = null;
  }
}

const byMainFirst = (a, b) => a === 'odometer.json' ? -1 : b === 'odometer.json' ? 1 : a.localeCompare(b);

async function load() {
  if (loading) return;
  loading = true;
  TODAY = todayLisbon();
  try {
    const cfg = getCfg();
    if (!cfg.owner || !cfg.repo || !cfg.branch || !cfg.dataDir) throw new Error('settings incomplete');
    const listing = await gh(cfg, cfg.dataDir, 'application/vnd.github+json');
    const names = listing.filter(f => f.type === 'file').map(f => f.name);
    const odoNames = names.filter(n => ODO_RE.test(n)).sort(byMainFirst);
    const statNames = names.filter(n => STATS_RE.test(n)).sort();
    if (!odoNames.length) throw new Error(`no odometer files in ${cfg.dataDir}`);
    const fetchFile = async n => ({ name:n, data: await gh(cfg, `${cfg.dataDir}/${n}`, 'application/vnd.github.raw+json') });
    const [odo, stats, log] = await Promise.all([
      Promise.all(odoNames.map(fetchFile)),
      Promise.all(statNames.map(fetchFile)),
      names.includes(LOG_FILE) ? fetchFile(LOG_FILE).then(f => f.data) : null
    ]);
    buildModel(odo, stats, log);
    ERROR = null;
  } catch (err) {
    ERROR = err.message || String(err);
  } finally {
    loading = false;
    LOADED = true;
    if (CARS.length) S.calYear = clampYear(S.calYear);
    readHash();
    renderBanner();
    render();
  }
}

window.addEventListener('hashchange', () => { readHash(); render(); });
document.addEventListener('visibilitychange', () => { if (!document.hidden) load(); });
setInterval(load, REFRESH_MS);

readHash();
render();
load();
