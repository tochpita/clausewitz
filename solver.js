/*
 * Clausewitz — an instrumented CDCL SAT solver.
 *
 *   • two-watched-literal unit propagation
 *   • 1-UIP conflict analysis, clause learning, non-chronological backjumping
 *   • VSIDS branching with phase saving, Luby restarts
 *   • emits a DRUP proof; UNSAT answers are re-checked by an independent RUP checker
 *   • every step returns an event, so a UI can replay the search one decision at a time
 *
 * Zero dependencies. Works in browsers and Node.
 */
function ClausewitzFactory() {
  "use strict";

  // Literal encoding: variable v (1-based) → 2v for x, 2v+1 for ¬x.
  const toLit = (d) => (d > 0 ? d << 1 : ((-d) << 1) | 1);
  const toDimacs = (L) => (L & 1 ? -(L >> 1) : L >> 1);

  function luby(y, x) {
    let size = 1, seq = 0;
    while (size < x + 1) { seq++; size = 2 * size + 1; }
    while (size - 1 !== x) { size = (size - 1) >> 1; seq--; x = x % size; }
    return Math.pow(y, seq);
  }

  // ───────────────────────────────────────────────────────── solver

  class Solver {
    constructor(numVars, clauses, opts = {}) {
      const n = (this.n = numVars);
      this.restartBase = opts.restartBase || 50;
      this.varDecay = opts.varDecay || 0.95;
      this.clauses = [];
      this.isLearnt = [];
      this.watches = Array.from({ length: 2 * n + 2 }, () => []);
      this.assign = new Int8Array(n + 1);
      this.level = new Int32Array(n + 1);
      this.reason = new Int32Array(n + 1).fill(-1);
      this.activity = new Float64Array(n + 1);
      this.polarity = new Uint8Array(n + 1).fill(1);
      this.varInc = 1;
      this.trail = [];
      this.trailLim = [];
      this.qhead = 0;
      this.status = "running";
      this.phase = "propagate";
      this.conflict = -1;
      this.restarts = 0;
      this.conflictsSinceRestart = 0;
      this.stats = { decisions: 0, propagations: 0, conflicts: 0, learned: 0, learnedLits: 0, restarts: 0, maxLevel: 0, steps: 0 };
      this.history = { level: [], size: [], jump: [] };
      this.proof = []; // DRUP lemmas (DIMACS ints); [] is the empty clause
      this.original = clauses;

      for (const raw of clauses) {
        if (this.status !== "running") break;
        const set = new Set();
        let taut = false;
        for (const d of raw) {
          const L = toLit(d);
          if (set.has(L ^ 1)) taut = true;
          set.add(L);
        }
        if (taut) continue;
        const lits = Array.from(set);
        if (lits.length === 0) { this.status = "unsat"; this.proof.push([]); break; }
        if (lits.length === 1) {
          const v = this.value(lits[0]);
          if (v === -1) { this.status = "unsat"; this.proof.push([]); }
          else if (v === 0) this.enqueue(lits[0], -1);
          continue;
        }
        this.addClause(lits, false);
      }
    }

    value(L) {
      const a = this.assign[L >> 1];
      return L & 1 ? -a : a;
    }
    get decisionLevel() { return this.trailLim.length; }

    addClause(lits, learnt) {
      const ci = this.clauses.length;
      this.clauses.push(lits);
      this.isLearnt.push(learnt);
      this.watches[lits[0]].push(ci);
      this.watches[lits[1]].push(ci);
      return ci;
    }

    enqueue(L, from) {
      const v = L >> 1;
      this.assign[v] = L & 1 ? -1 : 1;
      this.level[v] = this.trailLim.length;
      this.reason[v] = from;
      this.trail.push(L);
    }

    // Two-watched-literal BCP. Returns the index of a conflicting clause, or -1.
    propagate() {
      while (this.qhead < this.trail.length) {
        const p = this.trail[this.qhead++];
        const falseLit = p ^ 1;
        const ws = this.watches[falseLit];
        let i = 0, j = 0;
        this.stats.propagations++;
        while (i < ws.length) {
          const ci = ws[i++];
          const c = this.clauses[ci];
          if (c[0] === falseLit) { c[0] = c[1]; c[1] = falseLit; }
          if (this.value(c[0]) === 1) { ws[j++] = ci; continue; }
          let moved = false;
          for (let k = 2; k < c.length; k++) {
            if (this.value(c[k]) !== -1) {
              c[1] = c[k]; c[k] = falseLit;
              this.watches[c[1]].push(ci);
              moved = true;
              break;
            }
          }
          if (moved) continue;
          ws[j++] = ci;
          if (this.value(c[0]) === -1) {
            while (i < ws.length) ws[j++] = ws[i++];
            ws.length = j;
            this.qhead = this.trail.length;
            return ci;
          }
          this.enqueue(c[0], ci);
        }
        ws.length = j;
      }
      return -1;
    }

    bumpVar(v) {
      if ((this.activity[v] += this.varInc) > 1e100) {
        for (let u = 1; u <= this.n; u++) this.activity[u] *= 1e-100;
        this.varInc *= 1e-100;
      }
    }

    backtrack(lvl) {
      if (this.trailLim.length <= lvl) return;
      const stop = this.trailLim[lvl];
      for (let i = this.trail.length - 1; i >= stop; i--) {
        const v = this.trail[i] >> 1;
        this.polarity[v] = this.assign[v] < 0 ? 1 : 0; // phase saving
        this.assign[v] = 0;
        this.reason[v] = -1;
      }
      this.trail.length = stop;
      this.trailLim.length = lvl;
      this.qhead = stop;
    }

    pickBranchVar() {
      let best = 0, bestAct = -1;
      for (let v = 1; v <= this.n; v++) {
        if (this.assign[v] === 0 && this.activity[v] > bestAct) { best = v; bestAct = this.activity[v]; }
      }
      return best;
    }

    // Implication graph of the current conflict: the cone of current-level literals that
    // lead to it, plus the lower-level literals feeding that cone.
    implicationGraph(confl, cap = 140) {
      const dl = this.decisionLevel;
      const nodes = new Map(), edges = [], queue = [];
      const pos = new Map();
      for (let i = this.trailLim[dl - 1] || 0; i < this.trail.length; i++) pos.set(this.trail[i] >> 1, i);
      const add = (v) => {
        if (nodes.has(v)) return;
        nodes.set(v, {
          v, lit: this.assign[v] > 0 ? v : -v, level: this.level[v], pos: pos.has(v) ? pos.get(v) : -1,
          decision: this.reason[v] === -1 && this.level[v] > 0,
          reason: this.reason[v] >= 0 ? this.clauses[this.reason[v]].map(toDimacs) : null,
        });
        if (this.level[v] === dl && this.reason[v] !== -1) queue.push(v);
      };
      for (const q of this.clauses[confl]) { add(q >> 1); edges.push([q >> 1, 0]); }
      while (queue.length && nodes.size < cap) {
        const v = queue.shift();
        const c = this.clauses[this.reason[v]];
        for (let k = 1; k < c.length; k++) { add(c[k] >> 1); edges.push([c[k] >> 1, v]); }
      }
      return { level: dl, nodes: Array.from(nodes.values()), edges, conflictClause: this.clauses[confl].map(toDimacs), truncated: queue.length > 0 };
    }

    // 1-UIP conflict analysis.
    analyze(confl) {
      const seen = new Uint8Array(this.n + 1);
      const learnt = [0];
      const dl = this.decisionLevel;
      let pathC = 0, p = -1, idx = this.trail.length - 1, c = confl;
      const resolved = [];
      do {
        const clause = this.clauses[c];
        resolved.push(c);
        for (let j = p === -1 ? 0 : 1; j < clause.length; j++) {
          const q = clause[j], v = q >> 1;
          if (!seen[v] && this.level[v] > 0) {
            seen[v] = 1;
            this.bumpVar(v);
            if (this.level[v] >= dl) pathC++;
            else learnt.push(q);
          }
        }
        while (!seen[this.trail[idx] >> 1]) idx--;
        p = this.trail[idx--];
        c = this.reason[p >> 1];
        seen[p >> 1] = 0;
        pathC--;
      } while (pathC > 0);
      learnt[0] = p ^ 1;

      let bt = 0;
      if (learnt.length > 1) {
        let maxI = 1;
        for (let k = 2; k < learnt.length; k++) if (this.level[learnt[k] >> 1] > this.level[learnt[maxI] >> 1]) maxI = k;
        [learnt[1], learnt[maxI]] = [learnt[maxI], learnt[1]];
        bt = this.level[learnt[1] >> 1];
      }
      return { learnt, bt, uip: p, resolutions: resolved.length };
    }

    // One observable step of the search. Returns an event, or null when finished.
    step() {
      if (this.status !== "running") return null;
      this.stats.steps++;

      if (this.phase === "analyze") {
        const dl = this.decisionLevel;
        const { learnt, bt, uip, resolutions } = this.analyze(this.conflict);
        this.varInc /= this.varDecay;
        this.backtrack(bt);
        const clause = learnt.map(toDimacs);
        this.proof.push(clause);
        this.stats.learned++;
        this.stats.learnedLits += learnt.length;
        this.history.size.push(learnt.length);
        this.history.jump.push(dl - bt);
        if (learnt.length === 1) this.enqueue(learnt[0], -1);
        else this.enqueue(learnt[0], this.addClause(learnt, true));
        this.phase = "propagate";
        this.conflictsSinceRestart++;
        return { type: "learn", clause, uip: toDimacs(uip), from: dl, to: bt, resolutions, asserted: toDimacs(learnt[0]) };
      }

      if (this.phase === "propagate") {
        const before = this.trail.length;
        const confl = this.propagate();
        const implied = this.trail.slice(before).map(toDimacs);
        this.phase = "decide";
        if (confl >= 0) {
          this.stats.conflicts++;
          this.history.level.push(this.decisionLevel);
          if (this.decisionLevel === 0) {
            this.status = "unsat";
            this.proof.push([]);
            return { type: "unsat", implied, conflictClause: this.clauses[confl].map(toDimacs) };
          }
          this.phase = "analyze";
          this.conflict = confl;
          return { type: "conflict", implied, level: this.decisionLevel, graph: this.implicationGraph(confl) };
        }
        if (implied.length) return { type: "propagate", implied, level: this.decisionLevel };
      }

      // decide (or restart)
      if (this.conflictsSinceRestart >= luby(2, this.restarts) * this.restartBase) {
        this.conflictsSinceRestart = 0;
        this.restarts++;
        this.stats.restarts++;
        const from = this.decisionLevel;
        this.backtrack(0);
        this.phase = "propagate";
        return { type: "restart", from, next: luby(2, this.restarts) * this.restartBase };
      }
      const v = this.pickBranchVar();
      if (!v) {
        this.status = "sat";
        return { type: "sat", model: this.model() };
      }
      this.trailLim.push(this.trail.length);
      const L = this.polarity[v] ? (v << 1) | 1 : v << 1;
      this.enqueue(L, -1);
      this.stats.decisions++;
      if (this.decisionLevel > this.stats.maxLevel) this.stats.maxLevel = this.decisionLevel;
      this.phase = "propagate";
      return { type: "decide", lit: toDimacs(L), level: this.decisionLevel, activity: this.activity[v] };
    }

    solve(maxSteps = Infinity) {
      let ev, k = 0;
      while ((ev = this.step()) && ++k < maxSteps) {}
      return this.status;
    }

    model() {
      const m = new Int8Array(this.n + 1);
      for (let v = 1; v <= this.n; v++) m[v] = this.assign[v] || -1;
      return m;
    }
  }

  // ───────────────────────────────────────────────────────── independent certificate checks

  function verifyModel(clauses, model) {
    for (let i = 0; i < clauses.length; i++) {
      if (!clauses[i].some((d) => (d > 0 ? model[d] > 0 : model[-d] < 0))) return { ok: false, clause: i };
    }
    return { ok: true };
  }

  // A from-scratch reverse-unit-propagation checker for DRUP proofs (deletions not used).
  // It shares no code with the solver, so a solver bug cannot vouch for itself.
  class RupChecker {
    constructor(n) {
      this.n = n;
      this.assign = new Int8Array(n + 1);
      this.trail = [];
      this.watch = new Map();
      this.clauses = [];
      this.inconsistent = false;
    }
    val(d) { const a = this.assign[Math.abs(d)]; return d > 0 ? a : -a; }
    set(d) { this.assign[Math.abs(d)] = d > 0 ? 1 : -1; this.trail.push(d); }
    w(d) { let l = this.watch.get(d); if (!l) this.watch.set(d, (l = [])); return l; }
    propagate(from) {
      for (let h = from; h < this.trail.length; h++) {
        const f = -this.trail[h];
        const list = this.w(f);
        for (let i = 0; i < list.length; i++) {
          const c = list[i];
          if (c[0] === f) { c[0] = c[1]; c[1] = f; }
          if (this.val(c[0]) === 1) continue;
          let k = 2;
          while (k < c.length && this.val(c[k]) === -1) k++;
          if (k < c.length) {
            c[1] = c[k]; c[k] = f;
            this.w(c[1]).push(c);
            list[i] = list[list.length - 1]; list.pop(); i--;
            continue;
          }
          if (this.val(c[0]) === -1) return true;
          this.set(c[0]);
        }
      }
      return false;
    }
    add(clause) {
      if (this.inconsistent) return;
      const c = Array.from(new Set(clause));
      if (c.some((d) => c.includes(-d))) return;
      c.sort((a, b) => this.val(b) - this.val(a)); // non-false literals first
      const live = c.filter((d) => this.val(d) !== -1);
      if (c.some((d) => this.val(d) === 1)) { if (c.length >= 2) this.attach(c); return; }
      if (live.length === 0) { this.inconsistent = true; return; }
      if (live.length === 1) {
        const mark = this.trail.length;
        this.set(live[0]);
        if (c.length >= 2) this.attach(c);
        if (this.propagate(mark)) this.inconsistent = true;
        return;
      }
      this.attach(c);
    }
    attach(c) { this.clauses.push(c); this.w(c[0]).push(c); this.w(c[1]).push(c); }
    isRUP(clause) {
      if (this.inconsistent) return true;
      const mark = this.trail.length;
      let conflict = false;
      for (const d of clause) {
        const v = this.val(d);
        if (v === 1) { conflict = true; break; }
        if (v === 0) this.set(-d);
      }
      if (!conflict) conflict = this.propagate(mark);
      for (let i = this.trail.length - 1; i >= mark; i--) this.assign[Math.abs(this.trail[i])] = 0;
      this.trail.length = mark;
      return conflict;
    }
  }

  function checkProof(numVars, clauses, lemmas) {
    const chk = new RupChecker(numVars);
    for (const c of clauses) chk.add(c);
    for (let i = 0; i < lemmas.length; i++) {
      if (!chk.isRUP(lemmas[i])) return { ok: false, failedAt: i, lemma: lemmas[i] };
      chk.add(lemmas[i]);
    }
    const last = lemmas[lemmas.length - 1];
    if (!last || last.length !== 0) return { ok: false, failedAt: lemmas.length, lemma: null, reason: "proof does not end with the empty clause" };
    return { ok: true, lemmas: lemmas.length };
  }

  // ───────────────────────────────────────────────────────── DIMACS

  function parseDimacs(text) {
    let numVars = 0, declared = -1;
    const clauses = [];
    let cur = [];
    for (const rawLine of text.split(/\r?\n/)) {
      const line = rawLine.trim();
      if (!line || line[0] === "c") continue;
      if (line[0] === "%") break;
      if (line[0] === "p") {
        const m = line.match(/^p\s+cnf\s+(\d+)\s+(\d+)/);
        if (!m) throw new Error(`bad problem line: "${line}"`);
        numVars = +m[1];
        declared = +m[2];
        continue;
      }
      for (const tok of line.split(/\s+/)) {
        const d = Number(tok);
        if (!Number.isInteger(d)) throw new Error(`not an integer: "${tok}"`);
        if (d === 0) { clauses.push(cur); cur = []; }
        else { cur.push(d); numVars = Math.max(numVars, Math.abs(d)); }
      }
    }
    if (cur.length) clauses.push(cur);
    return { numVars, clauses, declared };
  }

  function toDimacsText(p) {
    return `c ${p.name}\np cnf ${p.numVars} ${p.clauses.length}\n` + p.clauses.map((c) => c.join(" ") + " 0").join("\n") + "\n";
  }

  // ───────────────────────────────────────────────────────── problem encoders

  function atMostOne(lits, out) {
    for (let i = 0; i < lits.length; i++) for (let j = i + 1; j < lits.length; j++) out.push([-lits[i], -lits[j]]);
  }

  function queens(n) {
    const x = (r, c) => r * n + c + 1;
    const cl = [];
    for (let r = 0; r < n; r++) cl.push(Array.from({ length: n }, (_, c) => x(r, c)));
    for (let r = 0; r < n; r++) atMostOne(Array.from({ length: n }, (_, c) => x(r, c)), cl);
    for (let c = 0; c < n; c++) atMostOne(Array.from({ length: n }, (_, r) => x(r, c)), cl);
    for (let d = -(n - 1); d <= n - 1; d++) {
      const diag = [], anti = [];
      for (let r = 0; r < n; r++) {
        const c1 = r + d, c2 = n - 1 - r + d;
        if (c1 >= 0 && c1 < n) diag.push(x(r, c1));
        if (c2 >= 0 && c2 < n) anti.push(x(r, c2));
      }
      atMostOne(diag, cl);
      atMostOne(anti, cl);
    }
    return {
      name: `${n}-queens`, kind: "queens", size: n, numVars: n * n, clauses: cl,
      describe: (v) => `Q(${Math.floor((v - 1) / n) + 1},${((v - 1) % n) + 1})`,
    };
  }

  function sudoku(givens) {
    const x = (r, c, d) => 81 * r + 9 * c + d + 1;
    const cl = [];
    for (let r = 0; r < 9; r++) for (let c = 0; c < 9; c++) {
      const cell = Array.from({ length: 9 }, (_, d) => x(r, c, d));
      cl.push(cell);
      atMostOne(cell, cl);
    }
    for (let d = 0; d < 9; d++) {
      for (let i = 0; i < 9; i++) {
        const row = [], col = [], box = [];
        for (let j = 0; j < 9; j++) {
          row.push(x(i, j, d));
          col.push(x(j, i, d));
          box.push(x(3 * Math.floor(i / 3) + Math.floor(j / 3), 3 * (i % 3) + (j % 3), d));
        }
        for (const g of [row, col, box]) { cl.push(g); atMostOne(g, cl); }
      }
    }
    const grid = givens.replace(/[^0-9.]/g, "");
    for (let k = 0; k < 81; k++) {
      const ch = grid[k];
      if (ch && ch !== "." && ch !== "0") cl.push([x(Math.floor(k / 9), k % 9, +ch - 1)]);
    }
    return {
      name: "sudoku", kind: "sudoku", givens: grid, numVars: 729, clauses: cl,
      describe: (v) => { const k = v - 1; return `r${Math.floor(k / 81) + 1}c${Math.floor(k / 9) % 9 + 1}=${(k % 9) + 1}`; },
    };
  }

  function pigeonhole(holes) {
    const pigeons = holes + 1;
    const x = (p, h) => p * holes + h + 1;
    const cl = [];
    for (let p = 0; p < pigeons; p++) cl.push(Array.from({ length: holes }, (_, h) => x(p, h)));
    for (let h = 0; h < holes; h++) atMostOne(Array.from({ length: pigeons }, (_, p) => x(p, h)), cl);
    return {
      name: `pigeonhole ${pigeons}→${holes}`, kind: "php", pigeons, holes, numVars: pigeons * holes, clauses: cl,
      describe: (v) => `pigeon ${Math.floor((v - 1) / holes) + 1} → hole ${((v - 1) % holes) + 1}`,
    };
  }

  function mulberry32(seed) {
    return () => {
      seed |= 0; seed = (seed + 0x6d2b79f5) | 0;
      let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  }

  function random3sat(n, ratio, seed = 1) {
    const rnd = mulberry32(seed);
    const m = Math.round(n * ratio);
    const cl = [];
    for (let i = 0; i < m; i++) {
      const vs = new Set();
      while (vs.size < 3) vs.add(1 + Math.floor(rnd() * n));
      cl.push(Array.from(vs, (v) => (rnd() < 0.5 ? -v : v)));
    }
    return { name: `random 3-SAT n=${n} m=${m} (ratio ${ratio})`, kind: "random", numVars: n, clauses: cl, describe: (v) => `x${v}` };
  }

  function graphColoring(edges, numNodes, k, name) {
    const x = (node, col) => node * k + col + 1;
    const cl = [];
    for (let v = 0; v < numNodes; v++) {
      const cs = Array.from({ length: k }, (_, c) => x(v, c));
      cl.push(cs);
      atMostOne(cs, cl);
    }
    for (const [a, b] of edges) for (let c = 0; c < k; c++) cl.push([-x(a, c), -x(b, c)]);
    cl.push([x(0, 0)]); // symmetry breaking: node 0 gets colour 1
    return {
      name, kind: "coloring", edges, numNodes, k, numVars: numNodes * k, clauses: cl,
      describe: (v) => `node ${Math.floor((v - 1) / k)} = colour ${((v - 1) % k) + 1}`,
    };
  }

  const PETERSEN = [[0, 1], [1, 2], [2, 3], [3, 4], [4, 0], [0, 5], [1, 6], [2, 7], [3, 8], [4, 9], [5, 7], [7, 9], [9, 6], [6, 8], [8, 5]];

  return {
    Solver, RupChecker, verifyModel, checkProof, parseDimacs, toDimacsText, luby,
    encoders: { queens, sudoku, pigeonhole, random3sat, graphColoring, PETERSEN },
  };
}

if (typeof module !== "undefined" && module.exports) module.exports = ClausewitzFactory();
else if (typeof self !== "undefined") self.Clausewitz = ClausewitzFactory();
