// Shared test runner for the browser (tests/index.html) and Node (`node tests/node.js`).
function runClausewitzTests(CW) {
  const { Solver, verifyModel, checkProof, parseDimacs, toDimacsText, encoders: E } = CW;
  const results = [];
  const test = (name, fn) => {
    try { const d = fn(); results.push({ name, ok: d === true || d === undefined, detail: d === true || d === undefined ? "" : String(d) }); }
    catch (e) { results.push({ name, ok: false, detail: "threw: " + e.message }); }
  };

  // Solve and independently certify the answer.
  function solveCertified(p) {
    const s = new Solver(p.numVars, p.clauses);
    const status = s.solve();
    if (status === "sat") {
      const v = verifyModel(p.clauses, s.model());
      if (!v.ok) throw new Error(`model violates clause ${v.clause}`);
    } else if (status === "unsat") {
      const c = checkProof(p.numVars, p.clauses, s.proof);
      if (!c.ok) throw new Error(`DRUP proof rejected at lemma ${c.failedAt}${c.reason ? ": " + c.reason : ""}`);
    } else throw new Error("solver did not finish");
    return { status, s };
  }

  function bruteForce(n, clauses) {
    for (let m = 0; m < 1 << n; m++) {
      if (clauses.every((c) => c.some((d) => ((m >> (Math.abs(d) - 1)) & 1) === (d > 0 ? 1 : 0)))) return "sat";
    }
    return "unsat";
  }

  test("luby sequence", () => {
    const got = Array.from({ length: 15 }, (_, i) => CW.luby(2, i)).join(",");
    return got === "1,1,2,1,1,2,4,1,1,2,1,1,2,4,8" || `got ${got}`;
  });
  test("empty formula is SAT", () => solveCertified({ numVars: 3, clauses: [] }).status === "sat");
  test("empty clause is UNSAT", () => solveCertified({ numVars: 1, clauses: [[]] }).status === "unsat");
  test("contradicting units are UNSAT", () => solveCertified({ numVars: 1, clauses: [[1], [-1]] }).status === "unsat");
  test("tautologies are ignored", () => solveCertified({ numVars: 2, clauses: [[1, -1], [2]] }).status === "sat");
  test("DIMACS round trip", () => {
    const p = E.queens(5);
    const q = parseDimacs(toDimacsText(p));
    return (q.numVars === p.numVars && q.clauses.length === p.clauses.length && q.declared === p.clauses.length) || "mismatch";
  });
  test("DIMACS with comments and % terminator", () => {
    const q = parseDimacs("c hello\np cnf 3 2\n1 -2 0\n2 3\n 0\n%\n0\n");
    return (q.clauses.length === 2 && q.clauses[1].join() === "2,3") || JSON.stringify(q);
  });

  for (const n of [1, 2, 3, 4, 5, 6, 8, 10, 12]) {
    test(`${n}-queens is ${n === 2 || n === 3 ? "UNSAT" : "SAT"}`, () => {
      const { status, s } = solveCertified(E.queens(n));
      const want = n === 2 || n === 3 ? "unsat" : "sat";
      if (status !== want) return `got ${status}`;
      if (status === "sat") {
        let q = 0;
        for (let v = 1; v <= n * n; v++) if (s.assign[v] > 0) q++;
        if (q !== n) return `${q} queens placed`;
      }
    });
  }
  for (const h of [2, 3, 4, 5, 6, 7]) {
    test(`pigeonhole ${h + 1}→${h} is UNSAT with a verified proof`, () => solveCertified(E.pigeonhole(h)).status === "unsat" || "expected unsat");
  }
  test("hard sudoku solves and keeps the givens", () => {
    const g = "8..........36......7..9.2...5...7.......457.....1...3...1....68..85...1..9....4..";
    const p = E.sudoku(g);
    const { status, s } = solveCertified(p);
    if (status !== "sat") return "unsat?";
    const grid = [];
    for (let k = 0; k < 81; k++) for (let d = 0; d < 9; d++) if (s.assign[k * 9 + d + 1] > 0) grid[k] = d + 1;
    for (let k = 0; k < 81; k++) if (g[k] !== "." && +g[k] !== grid[k]) return `given at ${k} changed`;
    return grid.join("").startsWith("812753649") || "unexpected solution " + grid.join("");
  });
  test("contradictory sudoku is UNSAT with a verified proof", () =>
    solveCertified(E.sudoku("11" + ".".repeat(79))).status === "unsat" || "expected unsat");
  test("Petersen graph is 3-colourable", () => solveCertified(E.graphColoring(E.PETERSEN, 10, 3, "p3")).status === "sat" || "expected sat");
  test("Petersen graph is not 2-colourable", () => solveCertified(E.graphColoring(E.PETERSEN, 10, 2, "p2")).status === "unsat" || "expected unsat");

  test("300 random 3-SAT formulas (n=12) agree with brute force", () => {
    let sat = 0, unsat = 0;
    for (let seed = 1; seed <= 300; seed++) {
      const ratio = 3 + (seed % 7) * 0.5;
      const p = E.random3sat(12, ratio, seed);
      const want = bruteForce(12, p.clauses);
      const got = solveCertified(p).status;
      if (got !== want) return `seed ${seed}: solver says ${got}, brute force says ${want}`;
      if (got === "sat") sat++; else unsat++;
    }
    return (sat > 30 && unsat > 30) || `unbalanced sample: ${sat} sat / ${unsat} unsat`;
  });
  test("random 3-SAT n=60 at the threshold, 40 seeds, all certified", () => {
    for (let seed = 1; seed <= 40; seed++) solveCertified(E.random3sat(60, 4.26, seed));
  });
  test("tampered proof is rejected", () => {
    const p = E.pigeonhole(4);
    const s = new Solver(p.numVars, p.clauses);
    s.solve();
    const bad = s.proof.slice();
    bad.splice(0, 0, [1]); // "pigeon 1 sits in hole 1" is not implied
    return checkProof(p.numVars, p.clauses, bad).ok === false || "checker accepted a bogus lemma";
  });
  test("step() events are well-formed", () => {
    const p = E.queens(6);
    const s = new Solver(p.numVars, p.clauses);
    const kinds = new Set();
    let ev, sawGraph = false;
    while ((ev = s.step())) {
      kinds.add(ev.type);
      if (ev.type === "conflict") {
        if (!ev.graph.nodes.length || !ev.graph.edges.length) return "empty implication graph";
        sawGraph = true;
      }
      if (ev.type === "learn" && !(ev.to < ev.from)) return "learn did not backjump";
    }
    for (const k of ["decide", "propagate", "conflict", "learn", "sat"]) if (!kinds.has(k)) return "missing event " + k;
    return sawGraph;
  });
  return results;
}

if (typeof module !== "undefined" && module.exports) module.exports = runClausewitzTests;
