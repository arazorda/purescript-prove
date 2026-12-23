// Install exactly what npm would ship, with a fresh consumer workspace and
// no access to the repository's build output or CLI sources.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, utimesSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";

const cwd = mkdtempSync(join(tmpdir(), "prove-consumer-"));
function run(program, args, status = 0, dir = cwd) {
  const result = spawnSync(program, args, { cwd: dir, encoding: "utf8" });
  assert.equal(result.status, status, [program, ...args, result.error, result.stderr, result.stdout].join(" "));
  return result;
}
try {
  const archive = run("npm", ["pack", "--silent", "--ignore-scripts", "--pack-destination", cwd], 0, process.cwd()).stdout.trim();
  writeFileSync(join(cwd, "package.json"), '{"private":true,"type":"module"}');
  run("npm", ["install", "--no-audit", "--no-fund", "--ignore-scripts", "./" + archive]);
  for (const name of ["prove", "prove-aff"]) cpSync(resolve("packages", name), join(cwd, "packages", name), { recursive: true });
  writeFileSync(join(cwd, "spago.yaml"), readFileSync("spago.yaml", "utf8") + "\npackage:\n  name: consumer\n  dependencies: [prelude, maybe, prove, prove-aff]\n");
  mkdirSync(join(cwd, "src"));
  const cli = (status, ...args) => run("node_modules/.bin/purs-prove", ["-p", "consumer", ...args], status);
  const source = (name, pass) => writeFileSync(join(cwd, "src/Consumer.purs"), `module ${name} where

import Prelude
import Data.Maybe (Maybe(..))
import Proof (Theorem, theorem, qed, (===))
import Proof.Concurrent (EveryOrder, everyOrder, choose)

foreign import enabled :: Boolean

lookup :: Maybe Int -> Int
lookup x = case x of
${Array.from({ length: 12 }, (_, i) => "  Just " + i + " -> " + (i + 1)).join("\n")}
  _ -> 0

law :: Theorem
law = theorem (lookup (Just 11) === 12) qed

coin :: EveryOrder
coin = everyOrder do
  n <- choose "coin" [1, 2]
  pure (enabled && (${pass ? "n == 1 || n == 2" : "n == 1"}))
`);
  const foreign = (value) => {
    const file = join(cwd, "src/Consumer.js");
    writeFileSync(file, "export const enabled = " + value + ";\n");
    utimesSync(file, 1000000, 1000000);
  };
  foreign(true);
  source("Before", true);
  const inventory = JSON.parse(cli(0, "--list", "--json").stdout);
  assert.equal(inventory.attempted, 0);
  assert.equal(inventory.compileHit, false);
  assert.deepEqual(inventory.results.map((r) => r.name), ["Before.law", "Before.coin"]);
  const first = JSON.parse(cli(0, "--json", "--jobs", "1").stdout);
  assert.equal(first.compileHit, true);
  assert.deepEqual(first.results.map((r) => r.name), ["Before.law", "Before.coin"]);
  const folder = join(cwd, ".purs-prove/output/.prove");
  const generated = readFileSync(join(folder, "_Before-law.lean"), "utf8");
  assert.ok((generated.match(/\(match /g) ?? []).length <= 13);
  assert.ok(generated.length < 12000);
  assert.equal(JSON.parse(cli(0, "--json").stdout).cacheHits, 2);
  const index = join(folder, "..", "Before", "index.js");
  writeFileSync(index, "throw new Error('stale output')");
  assert.equal(JSON.parse(cli(0, "--json").stdout).compileHit, false);
  foreign(false);
  const changed = JSON.parse(cli(1, "--json").stdout);
  assert.equal(changed.compileHit, false);
  assert.equal(changed.results[1].reason, "counterexample");
  foreign(true);
  writeFileSync(join(folder, "ps_models.olean"), "corrupted cache");
  assert.equal(JSON.parse(cli(0, "--json").stdout).cacheHits, 1);
  const sample = cli(0, "--check", "Before.coin", "--orders", "0", "--samples", "50", "--seed", "-2");
  assert.match(sample.stdout, /SAMPLED/);
  assert.match(cli(1, "--check", "Before.coin", "--timeout", "1").stdout, /timed out/);
  writeFileSync(join(folder, "writer.lock"), String(process.pid));
  assert.match(cli(2).stderr, /Output in use/);
  rmSync(join(folder, "writer.lock"));
  source("After", false);
  assert.match(cli(2, "Before").stderr, /Module not found/);
  assert.match(cli(2, "--output", "cold", "Before").stderr, /Module not found/);
  const after = JSON.parse(cli(1, "--json", "After").stdout);
  assert.deepEqual(after.results.map((r) => r.verdict), ["proved", "failed"]);
  assert.equal(after.results[1].replay, "1");
  rmSync(join(cwd, "src/Consumer.purs"));
  rmSync(join(cwd, "src/Consumer.js"));
  writeFileSync(join(cwd, "src/Other.purs"), "module Other where\n");
  assert.match(cli(2, "After").stderr, /Module not found/);
  console.log("Installed consumer, cache, bounded match growth, watchdog, lock, rename and deletion passed");
} finally {
  rmSync(cwd, { recursive: true, force: true });
}
