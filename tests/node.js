#!/usr/bin/env node
// Run the Clausewitz test suite in Node: `node tests/node.js`
const CW = require("../solver.js");
const run = require("./runner.js");

const results = run(CW);
let failed = 0;
for (const r of results) {
  if (!r.ok) failed++;
  console.log(`${r.ok ? "✓" : "✖"} ${r.name}${r.ok ? "" : "  — " + r.detail}`);
}
console.log(`\n${results.length - failed} / ${results.length} passed`);
process.exit(failed ? 1 : 0);
