# ∧∨ Clausewitz

**Watch a modern SAT solver think. An instrumented CDCL solver you can step through one decision at a time. It draws the implication graph at every conflict, shows the 1-UIP cut it learns from, and has each UNSAT answer checked by an independent proof checker before reporting it. Zero dependencies, runs in the browser.**

### ▶ [Try it live](https://tochpita.github.io/clausewitz/) · [Run the test suite](https://tochpita.github.io/clausewitz/tests/)

![Stepping through a SAT search: decisions, a conflict, the implication graph and the learned clause](docs/demo.gif)

Most SAT solver explanations stop at "DPLL plus some heuristics". The parts that make CDCL solvers fast, such as clause learning from implication graphs and backjumping over unrelated decisions, are hard to picture from pseudo-code. Clausewitz shows them on real problems.

## Features

**The solver** (`solver.js`, dependency-free)
- Two-watched-literal unit propagation
- **1-UIP conflict analysis**, clause learning and **non-chronological backjumping**
- **VSIDS** branching with activity decay, **phase saving**, and **Luby restarts**
- Every call to `step()` returns an event (`decide`, `propagate`, `conflict`, `learn`, `restart`, `sat`, `unsat`), so the search can be replayed exactly

**Results you can trust**
- SAT answers are checked against every original clause.
- UNSAT answers produce a **DRUP proof**. A separate **reverse-unit-propagation checker** that shares no code with the solver replays it before the UI reports UNSAT. You can download the proof in the standard DRUP text format.

**The visualisation**
- **Implication graph** at each conflict: decision, implied literals, the earlier-level literals feeding them, and κ. After analysis it highlights the **first unique implication point**, the **conflict side** and the **cut** whose negation is the learned clause.
- A plain-English **narrative** of every step ("Learned (…) by resolving 22 clauses… backjump 15 → 12, skipping 2 levels…").
- Problem-specific boards: N-Queens, Sudoku with live pencil marks, pigeonhole, Petersen graph colouring, plus a variable grid for anything else.
- The trail by decision level, an event log, and charts of decision level and learned-clause length over time.

**The phase-transition experiment.** Generate hundreds of random 3-SAT formulas across clause/variable ratios α ∈ [2, 7], solve and certify each one, and plot P(satisfiable) against median solver effort. The sharp threshold near **α ≈ 4.27**, and the effort peak sitting exactly on it, appear in about ten seconds.

**Problems included:** N-Queens, the "world's hardest Sudoku", pigeonhole PHPₙ₊₁,ₙ (exponentially hard for resolution), Petersen graph k-colouring, seeded random 3-SAT, and any DIMACS CNF you paste.

## Tests

30 tests (`tests/`), including:
- **300 random 3-SAT formulas cross-checked against brute force** (every assignment of 12 variables)
- 40 formulas at the satisfiability threshold with n = 60, every answer certified
- pigeonhole 3→2 through 8→7, all with verified proofs
- a **tampered proof that must be rejected**, so the checker isn't a rubber stamp
- N-Queens (2 and 3 UNSAT; 1, 4…12 SAT), Sudoku (solution and givens checked), Petersen 2- and 3-colouring, DIMACS round-trips

The whole suite runs in under a second:

- In the browser: open [`tests/index.html`](https://tochpita.github.io/clausewitz/tests/)
- In Node: `node tests/node.js`

## Using the solver as a library

```js
const { Solver, checkProof, encoders } = require("./solver.js");
const p = encoders.pigeonhole(6);           // or parseDimacs(text)
const s = new Solver(p.numVars, p.clauses);
console.log(s.solve());                     // "unsat"
console.log(checkProof(p.numVars, p.clauses, s.proof)); // { ok: true, lemmas: … }

// or step through it
let ev;
while ((ev = s.step())) if (ev.type === "learn") console.log(ev.clause, ev.from, "→", ev.to);
```

## Run locally

It's static files only:

```sh
python -m http.server   # then open http://localhost:8000
```

## Further reading

- Marques-Silva & Sakallah, *GRASP: A Search Algorithm for Propositional Satisfiability* (1999): implication graphs and UIP learning
- Moskewicz et al., *Chaff: Engineering an Efficient SAT Solver* (2001): watched literals and VSIDS
- Eén & Sörensson, *An Extensible SAT-solver* (MiniSat, 2003)
- Wetzler, Heule & Hunt, *DRAT-trim* (2014): proof checking
- Mitchell, Selman & Levesque, *Hard and Easy Distributions of SAT Problems* (1992): the phase transition

## License

MIT
