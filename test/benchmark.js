// Structural assertions run on every machine. Durations and high-water
// memory are observations, never pass/fail thresholds.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { ordInt } from "../output/Data.Ord/index.js";
import { showInt } from "../output/Data.Show/index.js";
import { Always, search } from "../output/Proof.Machine.Search/index.js";
import * as turso from "../output/Proof.Turso/index.js";
import { runAff_ } from "../output/Effect.Aff/index.js";
import { Right } from "../output/Data.Either/index.js";

const clock = () => Number(process.hrtime.bigint()) / 1e6;
const report = (data) => process.stdout.write(JSON.stringify(data) + "\n");
async function measure(name, size, work, times) {
  await work();
  const ms = [];
  for (let i = 0; i < times; i++) {
    const start = clock();
    await work();
    ms.push(clock() - start);
  }
  ms.sort((a, b) => a - b);
  report({ name, size, medianMs: +ms[Math.floor(times / 2)].toFixed(3) });
}

const size = 50000;
const actions = Array.from({ length: 32 }, (_, i) => i + 1);
let transitions = 0;
const machine = { start: [0], actions, step: (x) => (a) => { transitions++; return (x + a) % size; } };
const check = search(ordInt)(showInt)(showInt)(machine)([new Always("in range", (x) => x >= 0 && x < size)]);
const start = clock();
const result = check({ limit: size, samples: 0, seed: 1 })();
assert.equal(result.verdict, "checked");
assert.equal(result.expanded, size);
assert.equal(transitions, actions.length * size);
report({ name: "safety", transitions, ms: Math.round(clock() - start), peakMiB: Math.round(process.resourceUsage().maxRSS / 1024) });

const run = (aff) => new Promise((resolve, reject) => runAff_((r) => () => r instanceof Right ? resolve(r.value0) : reject(r.value0))(aff)());
for (const n of [100, 200, 400]) {
  const table = await run(turso.table(await run(turso.newDatabase))([])(Array.from({ length: n }, (_, i) => i)));
  const update = turso.update(table)(() => true)((x) => x + 1);
  await measure("update", n, () => assert.equal(update({ value: () => {} })().value0, n), 5);
}

let warmed = false;
await measure("warm examples", 97, () => {
  const r = JSON.parse(execFileSync(process.execPath, ["cli/dist/cli.js", "-p", "prove-examples", "--json"], { encoding: "utf8" }));
  if (warmed) {
    assert.equal(r.compileHit, true);
    assert.equal(r.cacheHits, 84);
  }
  warmed = true;
  assert.equal(r.finished, 97);
  assert.equal(r.results.filter((x) => x.verdict === "checked").length, 14);
  assert.ok(r.success);
}, 3);

const { explore } = await import("../cli/explore/orders.js");
const explorer = globalThis[Symbol.for("purs-prove.explorer")];
for (const skip of [true, false]) {
  const serial = (_) => (success) => () => {
    let i = 0;
    const next = () => i++ < 800 ? explorer.anyTime("next", next) : success(true)();
    next();
  };
  await measure(skip ? "serial reduced" : "serial exhaustive", 800, async () => {
    const outcome = await explore(serial, { skip, limit: 10 });
    assert.equal(outcome.verdict, "checked");
    assert.equal(outcome.text, "1 order");
  }, 7);
}
