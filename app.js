/* Clausewitz UI. The solver lives in solver.js. */
(() => {
  "use strict";
  const CW = Clausewitz, E = CW.encoders;
  const $ = (s) => document.querySelector(s);
  const esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" }[c]));
  const SUDOKU = "8..........36......7..9.2...5...7.......457.....1...3...1....68..85...1..9....4..";

  // ───────────────────────────────────────── problem selection

  const PARAMS = {
    queens: [{ id: "n", label: "board size n", value: 6, min: 1, max: 40 }],
    sudoku: [{ id: "grid", label: "givens (81 chars, . = blank)", type: "textarea", value: SUDOKU }],
    php: [{ id: "holes", label: "holes (pigeons = holes + 1)", value: 5, min: 1, max: 10 }],
    color: [{ id: "k", label: "colours k", value: 3, min: 1, max: 6 }],
    random: [
      { id: "n", label: "variables n", value: 60, min: 3, max: 500 },
      { id: "ratio", label: "clauses / variables α", value: 4.26, step: 0.01, min: 0.5, max: 10 },
      { id: "seed", label: "seed", value: 7, min: 1, max: 1e9 },
    ],
    dimacs: [{ id: "text", type: "textarea", label: "DIMACS CNF", value: "c a tiny example\np cnf 3 4\n1 2 0\n-1 3 0\n-2 3 0\n-3 -1 0\n" }],
  };

  function renderParams() {
    const kind = $("#problem").value;
    $("#params").innerHTML = PARAMS[kind].map((p) =>
      p.type === "textarea"
        ? `<label style="flex-direction:column;align-items:stretch;gap:4px">${esc(p.label)}<textarea data-p="${p.id}" spellcheck="false">${esc(p.value)}</textarea></label>`
        : `<label>${esc(p.label)} <input type="number" data-p="${p.id}" value="${p.value}" min="${p.min}" max="${p.max}" step="${p.step || 1}"></label>`
    ).join("");
  }

  function readParams() {
    const kind = $("#problem").value, out = {};
    for (const p of PARAMS[kind]) {
      const el = document.querySelector(`[data-p="${p.id}"]`);
      out[p.id] = p.type === "textarea" ? el.value : Math.min(p.max, Math.max(p.min, Number(el.value) || p.value));
      p.value = out[p.id];
    }
    return out;
  }

  function buildProblem() {
    const kind = $("#problem").value, a = readParams();
    let p;
    if (kind === "queens") p = E.queens(a.n);
    else if (kind === "sudoku") p = E.sudoku(a.grid);
    else if (kind === "php") p = E.pigeonhole(a.holes);
    else if (kind === "color") p = E.graphColoring(E.PETERSEN, 10, a.k, `Petersen graph ${a.k}-colouring`);
    else if (kind === "random") p = E.random3sat(a.n, a.ratio, a.seed);
    else {
      const d = CW.parseDimacs(a.text);
      p = { name: "custom DIMACS", kind: "dimacs", numVars: d.numVars, clauses: d.clauses, describe: (v) => `x${v}` };
    }
    p.short = shortNamer(p);
    return p;
  }

  function shortNamer(p) {
    if (p.kind === "queens") return (v) => p.describe(v);
    if (p.kind === "sudoku") return (v) => p.describe(v);
    if (p.kind === "php") return (v) => `p${Math.floor((v - 1) / p.holes) + 1}h${((v - 1) % p.holes) + 1}`;
    if (p.kind === "coloring") return (v) => `n${Math.floor((v - 1) / p.k)}c${((v - 1) % p.k) + 1}`;
    return (v) => `x${v}`;
  }

  // ───────────────────────────────────────── state

  let problem, solver;
  let lastGraph = null, lastLearn = null, lastEvent = null, certified = null;
  let recent = new Set();
  let graphDirty = true, logLines = [];
  let playing = false, finishing = false;

  const litName = (d) => (d < 0 ? "¬" : "") + problem.short(Math.abs(d));
  const litLong = (d) => (d < 0 ? "¬" : "") + problem.describe(Math.abs(d));
  const clauseStr = (c) => (c.length ? "(" + c.map(litName).join(" ∨ ") + ")" : "⊥ (empty clause)");

  function load() {
    stop();
    try { problem = buildProblem(); }
    catch (e) { $("#pinfo").innerHTML = `<span style="color:var(--err)">${esc(e.message)}</span>`; return; }
    const lits = problem.clauses.reduce((s, c) => s + c.length, 0);
    $("#pinfo").innerHTML = `${esc(problem.name)}<br>${problem.numVars} variables · ${problem.clauses.length} clauses · ${lits} literals`;
    $("#boardTitle").textContent = { queens: "Board", sudoku: "Grid", php: "Pigeons × holes", coloring: "Graph" }[problem.kind] || "Assignment";
    reset();
  }

  function reset() {
    stop();
    solver = new CW.Solver(problem.numVars, problem.clauses);
    lastGraph = lastLearn = lastEvent = certified = null;
    recent = new Set();
    logLines = [];
    graphDirty = true;
    if (solver.status !== "running") certify();
    renderAll(true);
  }

  // ───────────────────────────────────────── stepping

  function handle(ev) {
    lastEvent = ev;
    switch (ev.type) {
      case "decide": recent = new Set([Math.abs(ev.lit)]); log(ev, `L${ev.level} decide ${litName(ev.lit)}`); break;
      case "propagate": recent = new Set(ev.implied.map(Math.abs)); log(ev, `L${ev.level} propagate ${ev.implied.length}: ${ev.implied.slice(0, 6).map(litName).join(" ")}${ev.implied.length > 6 ? " …" : ""}`); break;
      case "conflict": lastGraph = ev.graph; lastLearn = null; graphDirty = true; recent = new Set(ev.implied.map(Math.abs)); log(ev, `L${ev.level} CONFLICT in ${clauseStr(ev.graph.conflictClause)}`); break;
      case "learn": lastLearn = ev; graphDirty = true; recent = new Set([Math.abs(ev.asserted)]); log(ev, `learn ${clauseStr(ev.clause)} · backjump ${ev.from}→${ev.to}`); break;
      case "restart": log(ev, `restart (next after ${ev.next} conflicts)`); break;
      case "sat": log(ev, "SAT"); certify(); break;
      case "unsat": log(ev, "UNSAT — conflict at level 0"); certify(); break;
    }
  }
  function log(ev, text) {
    logLines.push([ev.type, text]);
    if (logLines.length > 600) logLines.splice(0, 200);
  }
  function step() {
    const ev = solver.step();
    if (ev) handle(ev);
    return ev;
  }

  function certify() {
    const t0 = performance.now();
    if (solver.status === "sat") {
      const r = CW.verifyModel(problem.clauses, solver.model());
      certified = { kind: "sat", ok: r.ok, ms: performance.now() - t0 };
    } else if (solver.status === "unsat") {
      const r = CW.checkProof(problem.numVars, problem.clauses, solver.proof);
      certified = { kind: "unsat", ok: r.ok, lemmas: solver.proof.length, ms: performance.now() - t0, failedAt: r.failedAt };
    }
  }

  const SPEEDS = [1, 2, 5, 12, 30, 100, 400, 2000, 10000, Infinity];
  const speed = () => (finishing ? Infinity : SPEEDS[+$("#speed").value]);
  let acc = 0, lastT = 0, lastHeavy = 0;

  function play() {
    if (solver.status !== "running") return;
    playing = true;
    acc = 1;
    lastT = 0;
    $("#play").textContent = "❚❚ Pause";
    requestAnimationFrame(frame);
  }
  function stop() {
    playing = finishing = false;
    $("#play").textContent = "▶ Play";
    $("#finish").textContent = "⏭ Finish";
  }
  function frame(t) {
    if (!playing) return;
    const sps = speed();
    acc += sps === Infinity ? Infinity : (lastT ? ((t - lastT) / 1000) * sps : 0);
    lastT = t;
    const deadline = performance.now() + 14;
    let k = 0;
    while (acc >= 1) {
      acc--;
      if (!step()) { stop(); break; }
      if ((++k & 63) === 0 && performance.now() > deadline) break;
      if (sps !== Infinity && performance.now() > deadline) break;
    }
    if (sps === Infinity) acc = 0;
    const heavy = sps <= 30 || t - lastHeavy > 120;
    if (heavy) lastHeavy = t;
    renderAll(heavy);
    if (playing) requestAnimationFrame(frame);
  }

  $("#step").onclick = () => { stop(); step(); renderAll(true); };
  $("#nextConflict").onclick = () => {
    stop();
    const t0 = performance.now();
    let ev;
    while ((ev = step()) && ev.type !== "conflict" && performance.now() - t0 < 3000) {}
    renderAll(true);
  };
  $("#play").onclick = () => (playing ? stop() : play());
  $("#finish").onclick = () => {
    if (finishing) { stop(); renderAll(true); return; }
    if (solver.status !== "running") return;
    finishing = true;
    $("#finish").textContent = "■ Stop";
    if (!playing) play();
  };
  $("#reset").onclick = reset;
  $("#load").onclick = load;
  $("#problem").onchange = () => { renderParams(); load(); };
  const showSpeed = () => { const s = SPEEDS[+$("#speed").value]; $("#speedLbl").textContent = s === Infinity ? "max" : `${s}/s`; };
  $("#speed").oninput = showSpeed;
  showSpeed();

  document.addEventListener("keydown", (e) => {
    if (/INPUT|TEXTAREA|SELECT/.test(e.target.tagName) || $("#view-solver").classList.contains("hidden")) return;
    if (e.key === " ") { e.preventDefault(); $("#play").click(); }
    else if (e.key === "s") $("#step").click();
    else if (e.key === "c") $("#nextConflict").click();
  });

  // ───────────────────────────────────────── rendering

  function renderAll(heavy) {
    renderStats();
    renderVerdict();
    renderCharts();
    if (heavy) {
      renderBoard();
      renderTrail();
      renderLog();
      renderNarrative();
      if (graphDirty) { renderGraph(); graphDirty = false; }
    }
    $("#step").disabled = $("#nextConflict").disabled = $("#play").disabled = solver.status !== "running";
    $("#finish").disabled = solver.status !== "running" && !finishing;
  }

  function renderStats() {
    const s = solver.stats;
    const assigned = solver.trail.length;
    const rows = [
      ["decisions", s.decisions], ["propagations", s.propagations], ["conflicts", s.conflicts],
      ["learned clauses", s.learned], ["avg learned length", s.learned ? (s.learnedLits / s.learned).toFixed(1) : "–"],
      ["restarts", s.restarts], ["decision level", `${solver.decisionLevel} (max ${s.maxLevel})`],
      ["assigned", `${assigned} / ${problem.numVars}`], ["solver steps", s.steps],
    ];
    $("#stats").innerHTML = rows.map(([k, v]) => `<span>${k}</span><span>${typeof v === "number" ? v.toLocaleString() : v}</span>`).join("");
  }

  function renderVerdict() {
    const el = $("#verdict");
    $("#dlProof").disabled = !(certified && certified.kind === "unsat");
    if (!certified) { el.className = "verdict dim"; el.textContent = solver.status === "running" ? "Not solved yet." : ""; return; }
    el.className = "verdict";
    if (certified.kind === "sat") {
      el.innerHTML = `<b class="sat">SATISFIABLE</b><div class="cert">${certified.ok ? "✓" : "✖"} model checked against all ${problem.clauses.length} original clauses</div>`;
    } else {
      el.innerHTML = `<b class="unsat">UNSATISFIABLE</b><div class="cert">${certified.ok
        ? `✓ DRUP proof (${certified.lemmas} lemmas) verified by an independent RUP checker in ${certified.ms.toFixed(1)} ms`
        : `<span style="color:var(--err)">✖ proof check failed at lemma ${certified.failedAt}</span>`}</div>`;
    }
  }

  function renderLog() {
    const el = $("#log");
    el.innerHTML = logLines.slice(-150).map(([t, s]) => `<div class="ev-${t}">${esc(s)}</div>`).join("");
    el.scrollTop = el.scrollHeight;
  }

  function renderTrail() {
    const s = solver, dl = s.decisionLevel;
    let html = "";
    const first = Math.max(0, dl - 30);
    if (first > 0) html += `<div class="lvl"><span class="ln"></span><span class="more">… ${first} earlier levels</span></div>`;
    for (let L = first; L <= dl; L++) {
      const a = L === 0 ? 0 : s.trailLim[L - 1];
      const b = L === dl ? s.trail.length : s.trailLim[L];
      const lits = s.trail.slice(a, b);
      const shown = lits.slice(0, 18).map((x, i) => {
        const d = x & 1 ? -(x >> 1) : x >> 1;
        return `<span class="${L > 0 && i === 0 ? "d" : "i"}" title="${esc(litLong(d))}">${esc(litName(d))}</span>`;
      }).join("");
      html += `<div class="lvl"><span class="ln">L${L}</span><span class="lits">${shown || '<span class="more">∅</span>'}${lits.length > 18 ? `<span class="more">+${lits.length - 18}</span>` : ""}</span></div>`;
    }
    const el = $("#trail");
    el.innerHTML = html;
    el.scrollTop = el.scrollHeight;
  }

  function renderNarrative() {
    const ev = lastEvent, el = $("#narrative");
    const L = (d) => `<span class="lit" title="${esc(litLong(d))}">${esc(litName(d))}</span>`;
    const C = (c) => `<span class="lit">${esc(clauseStr(c))}</span>`;
    if (!ev) { el.innerHTML = `<span class="dim">Loaded <b>${esc(problem.name)}</b>. Step through the search, or press Play. Keyboard: <b>S</b> step · <b>C</b> next conflict · <b>Space</b> play/pause.</span>`; return; }
    switch (ev.type) {
      case "decide":
        el.innerHTML = `<b style="color:var(--dec)">Decision</b> at level ${ev.level}: VSIDS picks the most active unassigned variable and phase saving chooses its polarity → ${L(ev.lit)}. This is a guess; everything implied from here can be undone by backjumping.`;
        break;
      case "propagate":
        el.innerHTML = `<b style="color:var(--imp)">Unit propagation</b> at level ${ev.level}: ${ev.implied.length} clause${ev.implied.length === 1 ? "" : "s"} became unit and forced ${ev.implied.slice(0, 8).map(L).join(" ")}${ev.implied.length > 8 ? " …" : ""}. Two watched literals per clause mean only clauses watching a newly-false literal are visited.`;
        break;
      case "conflict": {
        const g = ev.graph;
        const cur = g.nodes.filter((n) => n.level === g.level).length;
        el.innerHTML = `<b style="color:var(--cside)">Conflict</b> at level ${ev.level}: every literal of ${C(g.conflictClause)} is false. The graph shows the ${cur} literal${cur === 1 ? "" : "s"} of this level that led here (and the earlier-level literals feeding them). <b>Step</b> to run 1-UIP analysis.`;
        break;
      }
      case "learn":
        el.innerHTML = `<b style="color:var(--uip)">Learned</b> ${C(ev.clause)} by resolving ${ev.resolutions} clause${ev.resolutions === 1 ? "" : "s"} backwards from κ until only one current-level literal remained: the <b>first unique implication point</b> ${L(ev.uip)}, which every path from the decision to the conflict passes through. The learned clause is the negation of the literals on the yellow cut. <b>Backjump</b> ${ev.from} → ${ev.to}${ev.from - ev.to > 1 ? ` (skipping ${ev.from - ev.to - 1} level${ev.from - ev.to - 1 === 1 ? "" : "s"})` : ""}, where it immediately asserts ${L(ev.asserted)}.`;
        break;
      case "restart":
        el.innerHTML = `<b style="color:#c792ea">Restart</b>: undo every decision but keep all ${solver.stats.learned} learned clauses and the variable activities. The next restart comes after ${ev.next} conflicts (Luby sequence × 50).`;
        break;
      case "sat":
        el.innerHTML = `<b style="color:var(--ok)">Satisfiable.</b> Every variable is assigned without conflict. The model was re-checked against every original clause.`;
        break;
      case "unsat":
        el.innerHTML = `<b style="color:var(--cside)">Unsatisfiable.</b> Propagation conflicts with no decisions on the trail, so the empty clause follows from the formula. The ${solver.proof.length - 1} learned clauses plus the empty clause form a DRUP proof, which an independent checker replays: each lemma must follow from the earlier ones by unit propagation alone.`;
        break;
    }
  }

  // ── implication graph

  function renderGraph() {
    const box = $("#graph");
    if (!lastGraph) {
      box.innerHTML = `<div class="empty"><div>Press <b>Next conflict</b> to watch the solver hit its first conflict and learn from it.</div></div>`;
      $("#graphTitle").textContent = "";
      return;
    }
    const g = lastGraph, lvl = g.level;
    const byVar = new Map(g.nodes.map((n) => [n.v, n]));
    const preds = new Map(), succs = new Map();
    for (const [u, w] of g.edges) {
      if (!preds.has(w)) preds.set(w, []);
      preds.get(w).push(u);
      if (!succs.has(u)) succs.set(u, []);
      succs.get(u).push(w);
    }
    const cur = g.nodes.filter((n) => n.level === lvl).sort((a, b) => a.pos - b.pos);
    const low = g.nodes.filter((n) => n.level !== lvl).sort((a, b) => b.level - a.level || a.v - b.v);
    const depth = new Map();
    for (const n of cur) {
      let d = 0;
      for (const u of preds.get(n.v) || []) if (byVar.get(u).level === lvl) d = Math.max(d, depth.get(u) + 1);
      depth.set(n.v, d);
    }
    const maxD = cur.length ? Math.max(...cur.map((n) => depth.get(n.v))) : -1;
    const curCols = [];
    for (let d = 0; d <= maxD; d++) curCols.push(cur.filter((n) => depth.get(n.v) === d).map((n) => n.v));
    const lowPer = Math.max(7, ...curCols.map((c) => c.length));
    const cols = [];
    for (let i = 0; i < low.length; i += lowPer) cols.push(low.slice(i, i + lowPer).map((n) => n.v));
    const nLow = cols.length;
    cols.push(...curCols, [0]); // κ last

    const colW = 118, rowH = 54, padX = 60, padY = 34;
    const maxRows = Math.max(...cols.map((c) => c.length));
    const W = padX * 2 + (cols.length - 1) * colW, H = padY * 2 + (maxRows - 1) * rowH + 20;
    const pos = new Map();
    const place = (ci) => {
      const col = cols[ci], top = (H - (col.length - 1) * rowH) / 2;
      col.forEach((v, i) => pos.set(v, { x: padX + ci * colW, y: top + i * rowH }));
    };
    for (let ci = 0; ci < Math.max(1, nLow); ci++) place(ci);
    for (let ci = Math.max(1, nLow); ci < cols.length; ci++) {
      const bary = (v) => { const ps = (preds.get(v) || []).filter((u) => pos.has(u)); return ps.length ? ps.reduce((s, u) => s + pos.get(u).y, 0) / ps.length : 0; };
      cols[ci].sort((a, b) => bary(a) - bary(b));
      place(ci);
    }

    // 1-UIP cut
    const uip = lastLearn ? Math.abs(lastLearn.uip) : 0;
    const cside = new Set();
    if (uip) {
      const q = [uip];
      while (q.length) for (const w of succs.get(q.shift()) || []) if (!cside.has(w)) { cside.add(w); if (w) q.push(w); }
    }
    const cutSrc = new Set(lastLearn ? lastLearn.clause.map(Math.abs) : []);

    let edges = "", nodes = "";
    for (const [u, w] of g.edges) {
      const a = pos.get(u), b = pos.get(w);
      if (!a || !b) continue;
      const cut = uip && !cside.has(u) && cside.has(w);
      const stroke = cut ? "var(--uip)" : w === 0 ? "var(--cside)" : byVar.get(u).level !== lvl ? "#3a4150" : "#5a6478";
      const x1 = a.x + 17, x2 = b.x - (w === 0 ? 20 : 19), mx = (x1 + x2) / 2;
      edges += `<path d="M${x1},${a.y} C${mx},${a.y} ${mx},${b.y} ${x2},${b.y}" fill="none" stroke="${stroke}" stroke-width="${cut ? 2.4 : 1.3}" ${cut ? 'stroke-dasharray="6 3"' : ""} marker-end="url(#ah${cut ? "c" : w === 0 ? "k" : ""})"/>`;
    }
    for (const n of g.nodes) {
      const p = pos.get(n.v);
      if (!p) continue;
      const isUip = n.v === uip;
      const fill = isUip ? "var(--uip)" : n.level !== lvl ? "var(--low)" : n.decision ? "var(--dec)" : cside.has(n.v) ? "var(--cside)" : "var(--imp)";
      const ring = cutSrc.has(n.v) ? `<circle r="22" fill="none" stroke="var(--uip)" stroke-width="1.5" stroke-dasharray="3 3"/>` : "";
      const why = n.reason ? `\nreason: ${clauseStr(n.reason)}` : n.decision ? "\ndecision" : "\nlevel-0 fact";
      nodes += `<g class="node" transform="translate(${p.x},${p.y})"><title>${esc(litLong(n.lit))} @ level ${n.level}${esc(why)}</title>${ring}
        <circle r="16" fill="${fill}" stroke="#0f1115" stroke-width="2"/>
        <text y="4" text-anchor="middle" font-size="11" font-weight="700" fill="#0f1115">${n.level}</text>
        <text y="31" text-anchor="middle" font-size="10.5" fill="#c9ced8" stroke="#161920" stroke-width="4" paint-order="stroke">${esc(litName(n.lit))}</text></g>`;
    }
    const k = pos.get(0);
    nodes += `<g transform="translate(${k.x},${k.y})"><title>conflict: ${esc(clauseStr(g.conflictClause))}</title>
      <rect x="-15" y="-15" width="30" height="30" transform="rotate(45)" fill="#fff"/><text y="5" text-anchor="middle" font-size="15" font-weight="700" fill="var(--err)">κ</text></g>`;
    const markers = [["", "#5a6478"], ["k", "var(--cside)"], ["c", "var(--uip)"]].map(([id, c]) =>
      `<marker id="ah${id}" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0,0 L10,5 L0,10 z" fill="${c}"/></marker>`).join("");
    const colLabels = (nLow ? `<text x="${padX + ((nLow - 1) * colW) / 2}" y="16" text-anchor="middle" font-size="10" fill="#7f8796">earlier levels</text>` : "") +
      `<text x="${padX + nLow * colW}" y="16" text-anchor="middle" font-size="10" fill="#7f8796">level ${lvl}</text>` +
      `<text x="${padX + (cols.length - 1) * colW}" y="16" text-anchor="middle" font-size="10" fill="#7f8796">conflict</text>`;
    box.innerHTML = `<svg viewBox="0 0 ${W} ${H}" preserveAspectRatio="xMidYMid meet" style="min-width:${Math.round(W * 0.7)}px;min-height:${Math.round(H * 0.7)}px"><defs>${markers}</defs>${colLabels}${edges}${nodes}</svg>`;
    $("#graphTitle").textContent = `— conflict #${solver.stats.conflicts} at level ${lvl}${g.truncated ? " (truncated)" : ""}${lastLearn ? " · analyzed" : ""}`;
  }

  // ── domain-specific boards

  const val = (v) => solver.assign[v];
  const isDecision = (v) => solver.assign[v] !== 0 && solver.reason[v] === -1 && solver.level[v] > 0;

  function renderBoard() {
    const el = $("#board");
    const k = problem.kind;
    if (k === "queens") el.innerHTML = gridBoard(problem.size, problem.size, (r, c) => r * problem.size + c + 1, "♛");
    else if (k === "php") el.innerHTML = gridBoard(problem.pigeons, problem.holes, (r, c) => r * problem.holes + c + 1, "●", "pigeon", "hole");
    else if (k === "sudoku") el.innerHTML = sudokuBoard();
    else if (k === "coloring") el.innerHTML = colorBoard();
    else el.innerHTML = varStrip();
  }

  function cellColor(v, base) {
    if (recent.has(v)) return "rgba(90,169,255,.28)";
    return base;
  }

  function gridBoard(rows, cols, idx, glyph, rlab, clab) {
    const s = Math.max(10, Math.min(36, Math.floor(300 / Math.max(rows, cols))));
    const off = rlab ? 18 : 0;
    let out = "";
    for (let r = 0; r < rows; r++) for (let c = 0; c < cols; c++) {
      const v = idx(r, c), a = val(v), x = off + c * s, y = off + r * s;
      const base = (r + c) % 2 ? "#1b1f27" : "#232833";
      out += `<rect x="${x}" y="${y}" width="${s}" height="${s}" fill="${cellColor(v, base)}"><title>${esc(problem.describe(v))}</title></rect>`;
      if (a > 0) out += `<text x="${x + s / 2}" y="${y + s * 0.72}" text-anchor="middle" font-size="${s * 0.68}" fill="${isDecision(v) ? "var(--dec)" : "#f2f4f8"}">${glyph}</text>`;
      else if (a < 0) out += `<text x="${x + s / 2}" y="${y + s * 0.66}" text-anchor="middle" font-size="${s * 0.42}" fill="${isDecision(v) ? "var(--dec)" : "#4a5262"}">×</text>`;
      if (isDecision(v)) out += `<rect x="${x + 1}" y="${y + 1}" width="${s - 2}" height="${s - 2}" fill="none" stroke="var(--dec)" stroke-width="2"/>`;
    }
    if (rlab) {
      for (let r = 0; r < rows; r++) out += `<text x="${off - 5}" y="${off + r * s + s * 0.65}" text-anchor="end" font-size="9" fill="#7f8796">${r + 1}</text>`;
      for (let c = 0; c < cols; c++) out += `<text x="${off + c * s + s / 2}" y="${off - 5}" text-anchor="middle" font-size="9" fill="#7f8796">${c + 1}</text>`;
    }
    const W = off + cols * s, H = off + rows * s;
    return `<svg viewBox="0 0 ${W} ${H}" width="${W}" height="${H}">${out}</svg>`;
  }

  function sudokuBoard() {
    const s = 34, givens = problem.givens;
    let out = "";
    for (let r = 0; r < 9; r++) for (let c = 0; c < 9; c++) {
      const base = 81 * r + 9 * c + 1, x = c * s, y = r * s;
      let digit = 0, dv = 0, hot = false;
      const cand = [];
      for (let d = 0; d < 9; d++) {
        const v = base + d;
        if (recent.has(v)) hot = true;
        if (val(v) > 0) { digit = d + 1; dv = v; } else if (val(v) === 0) cand.push(d + 1);
      }
      out += `<rect x="${x}" y="${y}" width="${s}" height="${s}" fill="${hot ? "rgba(90,169,255,.22)" : "#1b1f27"}" stroke="#2c323e"/>`;
      if (digit) {
        const given = givens[r * 9 + c] && givens[r * 9 + c] !== ".";
        const color = given ? "#f2f4f8" : isDecision(dv) ? "var(--dec)" : "var(--imp)";
        out += `<text x="${x + s / 2}" y="${y + s * 0.7}" text-anchor="middle" font-size="19" font-weight="${given ? 700 : 500}" fill="${color}">${digit}</text>`;
      } else {
        for (const d of cand) {
          const px = x + 6 + ((d - 1) % 3) * 11, py = y + 10 + Math.floor((d - 1) / 3) * 10;
          out += `<text x="${px}" y="${py}" text-anchor="middle" font-size="8" fill="#5b6475">${d}</text>`;
        }
        if (!cand.length) out += `<rect x="${x + 2}" y="${y + 2}" width="${s - 4}" height="${s - 4}" fill="none" stroke="var(--err)"/>`;
      }
    }
    for (let i = 0; i <= 3; i++) {
      out += `<line x1="${i * 3 * s}" y1="0" x2="${i * 3 * s}" y2="${9 * s}" stroke="#8a93a6" stroke-width="2"/>`;
      out += `<line x1="0" y1="${i * 3 * s}" x2="${9 * s}" y2="${i * 3 * s}" stroke="#8a93a6" stroke-width="2"/>`;
    }
    return `<svg viewBox="-1 -1 ${9 * s + 2} ${9 * s + 2}" width="${9 * s + 2}" height="${9 * s + 2}">${out}</svg>`;
  }

  const PALETTE = ["#ff9d3d", "#5aa9ff", "#5fd08a", "#c792ea", "#ffd84d", "#ff6b7a"];
  function colorBoard() {
    const R = 120, r = 58, cx = 150, cy = 140, k = problem.k;
    const pt = (i) => {
      const outer = i < 5, a = -Math.PI / 2 + ((i % 5) * 2 * Math.PI) / 5;
      return { x: cx + (outer ? R : r) * Math.cos(a), y: cy + (outer ? R : r) * Math.sin(a) };
    };
    const colorOf = (node) => { for (let c = 0; c < k; c++) if (val(node * k + c + 1) > 0) return c; return -1; };
    let out = "";
    for (const [a, b] of problem.edges) {
      const p = pt(a), q = pt(b), ca = colorOf(a), cb = colorOf(b);
      out += `<line x1="${p.x}" y1="${p.y}" x2="${q.x}" y2="${q.y}" stroke="${ca >= 0 && ca === cb ? "var(--err)" : "#3d4454"}" stroke-width="2"/>`;
    }
    for (let i = 0; i < 10; i++) {
      const p = pt(i), c = colorOf(i);
      const elim = Array.from({ length: k }, (_, j) => val(i * k + j + 1) < 0).filter(Boolean).length;
      out += `<circle cx="${p.x}" cy="${p.y}" r="16" fill="${c >= 0 ? PALETTE[c] : "#232833"}" stroke="${recent.has(i * k + 1) ? "#fff" : "#0f1115"}" stroke-width="2"><title>node ${i}</title></circle>`;
      out += `<text x="${p.x}" y="${p.y + 4}" text-anchor="middle" font-size="11" font-weight="700" fill="${c >= 0 ? "#0f1115" : "#7f8796"}">${c >= 0 ? i : `${k - elim}?`}</text>`;
    }
    return `<svg viewBox="0 0 300 280" width="300" height="280">${out}</svg>`;
  }

  function varStrip() {
    const n = Math.min(problem.numVars, 2500);
    const per = Math.ceil(Math.sqrt(n * 1.6));
    const s = Math.max(4, Math.min(22, Math.floor(320 / per)));
    let out = "";
    for (let v = 1; v <= n; v++) {
      const i = v - 1, x = (i % per) * s, y = Math.floor(i / per) * s, a = val(v);
      const fill = a > 0 ? "#5fd08a" : a < 0 ? "#ff6b7a" : "#2a2f3a";
      out += `<rect x="${x}" y="${y}" width="${s - 1}" height="${s - 1}" rx="1.5" fill="${fill}" ${isDecision(v) ? 'stroke="var(--dec)" stroke-width="2"' : recent.has(v) ? 'stroke="#fff"' : ""}><title>x${v} = ${a > 0 ? "true" : a < 0 ? "false" : "unassigned"}</title></rect>`;
    }
    const W = per * s, H = Math.ceil(n / per) * s;
    return `<svg viewBox="-1 -1 ${W + 2} ${H + 2}" width="${W + 2}" height="${H + 2}">${out}</svg>`;
  }

  // ── charts

  function setupCanvas(cv) {
    const dpr = window.devicePixelRatio || 1, w = cv.clientWidth, h = cv.clientHeight;
    if (cv.width !== Math.round(w * dpr) || cv.height !== Math.round(h * dpr)) { cv.width = Math.round(w * dpr); cv.height = Math.round(h * dpr); }
    const ctx = cv.getContext("2d");
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.clearRect(0, 0, w, h);
    return { ctx, w, h };
  }
  function series(cv, data, color, kind) {
    const { ctx, w, h } = setupCanvas(cv);
    ctx.font = "10px ui-monospace, monospace";
    if (!data.length) { ctx.fillStyle = "#4b5363"; ctx.fillText("no conflicts yet", 8, 16); return; }
    const buckets = Math.min(data.length, Math.floor(w - 8));
    const vals = [];
    for (let b = 0; b < buckets; b++) {
      const a = Math.floor((b * data.length) / buckets), z = Math.max(a + 1, Math.floor(((b + 1) * data.length) / buckets));
      let s = 0;
      for (let i = a; i < z; i++) s += data[i];
      vals.push(s / (z - a));
    }
    const max = Math.max(...vals, 1);
    const x = (b) => 4 + (b / Math.max(1, buckets - 1)) * (w - 8), y = (v) => h - 6 - (v / max) * (h - 20);
    ctx.strokeStyle = color; ctx.fillStyle = color; ctx.lineWidth = 1.4;
    if (kind === "area") {
      ctx.globalAlpha = 0.18;
      ctx.beginPath(); ctx.moveTo(x(0), h - 6);
      vals.forEach((v, b) => ctx.lineTo(x(b), y(v)));
      ctx.lineTo(x(buckets - 1), h - 6); ctx.fill();
      ctx.globalAlpha = 1;
    }
    ctx.beginPath();
    vals.forEach((v, b) => (b ? ctx.lineTo(x(b), y(v)) : ctx.moveTo(x(b), y(v))));
    ctx.stroke();
    ctx.fillStyle = "#7f8796";
    ctx.fillText(`max ${Math.max(...data)} · n=${data.length}${data.length > buckets ? " (averaged)" : ""}`, 8, 12);
  }
  function renderCharts() {
    series($("#chLevel"), solver.history.level, "#ff9d3d", "area");
    series($("#chSize"), solver.history.size, "#ffd84d", "line");
  }

  // ───────────────────────────────────────── downloads

  function download(name, text) {
    const a = document.createElement("a");
    a.href = URL.createObjectURL(new Blob([text], { type: "text/plain" }));
    a.download = name;
    a.click();
    setTimeout(() => URL.revokeObjectURL(a.href), 1000);
  }
  $("#dlCnf").onclick = () => download("problem.cnf", CW.toDimacsText(problem));
  $("#dlProof").onclick = () => download("proof.drup", solver.proof.map((c) => c.concat(0).join(" ")).join("\n") + "\n");

  // ───────────────────────────────────────── tabs

  document.querySelectorAll("#tabs button").forEach((b) => b.onclick = () => {
    document.querySelectorAll("#tabs button").forEach((x) => x.classList.toggle("active", x === b));
    for (const v of ["solver", "phase", "about"]) $("#view-" + v).classList.toggle("hidden", v !== b.dataset.tab);
    if (b.dataset.tab === "phase") drawPhase();
    if (b.dataset.tab === "about") renderAbout();
    if (b.dataset.tab === "solver") renderAll(true);
  });

  // ───────────────────────────────────────── phase transition experiment

  const RATIOS = Array.from({ length: 21 }, (_, i) => +(2 + i * 0.25).toFixed(2));
  let pt = null;
  $("#ptRun").onclick = () => {
    if (pt && pt.running) { pt.running = false; return; }
    const n = Math.max(10, Math.min(150, +$("#ptN").value || 50));
    const K = Math.max(4, Math.min(200, +$("#ptK").value || 24));
    pt = { n, K, running: true, i: 0, rows: RATIOS.map((a) => ({ a, sat: 0, done: 0, conflicts: [] })), bad: 0 };
    $("#ptRun").textContent = "Stop";
    const total = RATIOS.length * K;
    const tick = () => {
      if (!pt.running) { $("#ptRun").textContent = "Run experiment"; return; }
      const t0 = performance.now();
      while (pt.i < total && performance.now() - t0 < 30) {
        const ri = pt.i % RATIOS.length, k = Math.floor(pt.i / RATIOS.length);
        const p = E.random3sat(n, RATIOS[ri], 100003 * (k + 1) + ri);
        const s = new CW.Solver(p.numVars, p.clauses);
        const st = s.solve();
        const ok = st === "sat" ? CW.verifyModel(p.clauses, s.model()).ok : CW.checkProof(p.numVars, p.clauses, s.proof).ok;
        if (!ok) pt.bad++;
        const row = pt.rows[ri];
        row.done++;
        if (st === "sat") row.sat++;
        row.conflicts.push(s.stats.conflicts);
        pt.i++;
      }
      $("#ptStatus").textContent = `${pt.i} / ${total} formulas solved and certified${pt.bad ? ` · ${pt.bad} certificate failures!` : ""}`;
      drawPhase();
      if (pt.i < total) setTimeout(tick, 0);
      else { pt.running = false; $("#ptRun").textContent = "Run experiment"; }
    };
    tick();
  };

  function drawPhase() {
    const cv = $("#ptChart");
    const { ctx, w, h } = setupCanvas(cv);
    const L = 54, R = 64, T = 20, B = 40;
    const x = (a) => L + ((a - 2) / 5) * (w - L - R);
    ctx.font = "11px ui-monospace, monospace";
    ctx.strokeStyle = "#272c37"; ctx.fillStyle = "#7f8796"; ctx.lineWidth = 1;
    for (let a = 2; a <= 7; a += 0.5) {
      ctx.beginPath(); ctx.moveTo(x(a), T); ctx.lineTo(x(a), h - B); ctx.stroke();
      ctx.fillText(a.toFixed(1), x(a) - 10, h - B + 16);
    }
    ctx.fillText("α = clauses / variables", w / 2 - 70, h - 8);
    for (let p = 0; p <= 1; p += 0.25) {
      const yy = T + (1 - p) * (h - T - B);
      ctx.beginPath(); ctx.moveTo(L, yy); ctx.lineTo(w - R, yy); ctx.stroke();
      ctx.fillStyle = "#ff9d3d"; ctx.fillText(p.toFixed(2), L - 38, yy + 4);
    }
    ctx.strokeStyle = "#ffd84d"; ctx.setLineDash([5, 4]);
    ctx.beginPath(); ctx.moveTo(x(4.267), T); ctx.lineTo(x(4.267), h - B); ctx.stroke();
    ctx.setLineDash([]);
    ctx.fillStyle = "#ffd84d"; ctx.fillText("α ≈ 4.27", x(4.267) + 5, T + 12);
    if (!pt) { ctx.fillStyle = "#7f8796"; ctx.fillText("Press “Run experiment”.", L + 20, T + 40); return; }
    const rows = pt.rows.filter((r) => r.done);
    const med = (arr) => { const s = arr.slice().sort((a, b) => a - b); return s.length ? s[Math.floor(s.length / 2)] : 0; };
    const maxC = Math.max(1, ...rows.map((r) => med(r.conflicts)));
    const yP = (p) => T + (1 - p) * (h - T - B), yC = (c) => T + (1 - c / maxC) * (h - T - B);
    const line = (pts, color) => {
      ctx.strokeStyle = color; ctx.fillStyle = color; ctx.lineWidth = 2.2;
      ctx.beginPath(); pts.forEach(([a, b], i) => (i ? ctx.lineTo(a, b) : ctx.moveTo(a, b))); ctx.stroke();
      pts.forEach(([a, b]) => { ctx.beginPath(); ctx.arc(a, b, 3, 0, 7); ctx.fill(); });
    };
    line(rows.map((r) => [x(r.a), yC(med(r.conflicts))]), "#5aa9ff");
    line(rows.map((r) => [x(r.a), yP(r.sat / r.done)]), "#ff9d3d");
    ctx.fillStyle = "#5aa9ff";
    for (let i = 0; i <= 4; i++) ctx.fillText(String(Math.round((maxC * i) / 4)), w - R + 8, yC((maxC * i) / 4) + 4);
    ctx.save(); ctx.translate(14, h / 2 + 40); ctx.rotate(-Math.PI / 2); ctx.fillStyle = "#ff9d3d"; ctx.fillText("P(satisfiable)", 0, 0); ctx.restore();
    ctx.save(); ctx.translate(w - 10, h / 2 - 60); ctx.rotate(Math.PI / 2); ctx.fillStyle = "#5aa9ff"; ctx.fillText("median conflicts", 0, 0); ctx.restore();
  }
  window.addEventListener("resize", () => { if (!$("#view-phase").classList.contains("hidden")) drawPhase(); else if (solver) renderCharts(); });

  // ───────────────────────────────────────── explainer

  let aboutDone = false;
  function renderAbout() {
    if (aboutDone) return;
    aboutDone = true;
    $("#about").innerHTML = `
<h2>Conflict-driven clause learning in five ideas</h2>
<p>A SAT solver decides whether a Boolean formula in conjunctive normal form has a satisfying assignment. Every industrial solver since Chaff (2001) is built on the same loop, and this page's solver implements all of it in a few hundred lines of dependency-free JavaScript.</p>
<pre>loop:
  conflict = propagate()                    # unit propagation with two watched literals
  if conflict:
    if decision_level == 0: return UNSAT     # the empty clause is derivable
    learnt, level = analyze(conflict)        # 1-UIP: resolve backwards along reasons
    backjump(level); add(learnt)             # non-chronological: may skip many levels
    decay_activities()                       # VSIDS: recent conflicts matter most
    if restart_due(): backjump(0)            # Luby schedule, keep learned clauses
  else:
    x = most_active_unassigned_var()         # VSIDS
    if x is None: return SAT
    assign(x, saved_phase(x)); new_level()   # phase saving</pre>
<h3>1 · Unit propagation and watched literals</h3>
<p>When all but one literal of a clause are false, the last one is forced. Instead of scanning every clause after every assignment, each clause <i>watches</i> two non-false literals; only when a watched literal becomes false is the clause visited, and the watch usually just moves. Backtracking never needs to touch the watches.</p>
<h3>2 · The implication graph</h3>
<p>Every forced literal records the clause that forced it (its <i>reason</i>). Reasons form a DAG from decisions to implied literals. A conflict is a clause whose literals are all false: node <code>κ</code>.</p>
<h3>3 · 1-UIP learning</h3>
<p>Starting from the conflicting clause, the solver repeatedly resolves with the reason of the most recently assigned current-level literal until exactly one current-level literal is left. That literal is the <b>first unique implication point</b>: a dominator of κ on this level. The resulting clause is the negation of the literals on a cut that separates the decision from the conflict. It's implied by the formula, it is never satisfied by the current trail, and it becomes unit after backjumping.</p>
<h3>4 · Non-chronological backjumping</h3>
<p>The learned clause's second-highest decision level is where it becomes unit. The solver jumps straight there, discarding all the intermediate decisions that had nothing to do with the conflict. Plain backtracking (DPLL) would retry them one by one.</p>
<h3>5 · VSIDS, phase saving, restarts</h3>
<p>Variables that appear in recent conflicts get their activity bumped, and all activities decay geometrically, so the search keeps focusing on the current hard core. Phase saving re-assigns a variable the polarity it last had, so restarts (on the Luby schedule 1,1,2,1,1,2,4,…) don't throw away the progress encoded in the trail.</p>
<h3>Trust, but verify</h3>
<p>A SAT answer comes with a model, which is easy to check. An UNSAT answer needs a proof. Every learned clause is a <b>RUP</b> lemma: assume its negation, propagate, and you get a conflict. The solver logs them in DRUP format, and an independent checker in <code>solver.js</code> that shares no code with the solver replays the proof before the UI says “UNSAT”. The proof downloads in the standard DRUP text format.</p>
<h3>Things to try</h3>
<p>• Pigeonhole 6→5: tiny but exponentially hard for resolution, and so for every CDCL solver. Watch the learned clauses pile up.<br>
• Sudoku: almost everything is solved by propagation; count the decisions.<br>
• Random 3-SAT at α = 4.26 versus α = 3 or 6 — then run the phase-transition experiment.</p>`;
  }

  // ───────────────────────────────────────── boot
  renderParams();
  load();
  window.cw = { get solver() { return solver; }, get problem() { return problem; } };
})();
