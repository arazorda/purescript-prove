// Lock down discovery, identity and failure categories independently of wording.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { resolve } from "node:path";
import { generator } from "../cli/explore/common.js";

const output = ".purs-prove/test-bogus";
const cli = (status, ...args) => {
  const run = spawnSync(process.execPath, ["cli/dist/cli.js", "--json", "--output", output, "-p", "prove-bogus", "--states", "2000", "--orders", "2000", ...args], { encoding: "utf8", maxBuffer: 1 << 25 });
  assert.equal(run.status, status, run.stderr || run.stdout);
  return JSON.parse(run.stdout);
};
const { results, discovered, attempted } = cli(1);
const expected = readFileSync("test/expected.txt", "utf8").trim().split("\n");
assert.equal(discovered, expected.length);
assert.equal(attempted, discovered);
assert.deepEqual(results.map((r) => [r.name, r.kind, r.verdict, r.reason].join(" ")).sort(), expected);
const observers = cli(1, "--no-skip", "Bogus.Observe");
for (const r of observers.results) {
  assert.equal(r.reason, "counterexample");
  const reduced = results.find((other) => other.name === r.name);
  assert.equal(reduced.reason, r.reason);
  assert.equal(typeof reduced.replay, "string");
}
const watched = results.find((r) => r.name === "Bogus.Observe.watched");
const repeated = cli(1, "--check", watched.name, "--replay", watched.replay);
assert.equal(repeated.results[0].text, watched.text);
assert.equal(repeated.results.length, 1);
const sampled = cli(1, "--orders", "0", "--samples", "50", "--seed", "-2", "--fail-on-sampled", "--check", "Bogus.Large.crowd");
assert.deepEqual(sampled.rejected, ["Bogus.Large.crowd"]);
assert.equal(sampled.results[0].verdict, "sampled");
for (const seed of [-2147483648, -2, -1, 0, 1, 2147483647]) {
  const random = generator(seed);
  assert.deepEqual(new Set(Array.from({ length: 100 }, () => random(2))), new Set([0, 1]));
}

// Execute the same terms as the rejected theorems in compiled JavaScript.
const load = (name) => import(resolve(output, name, "index.js"));
const { first } = await load("Bogus.Hygiene");
assert.equal(first(1)(2), 1);
const { over, normal, inverse } = await load("Bogus.Review");
const { euclideanRingInt } = await load("Data.EuclideanRing");
assert.equal(over, 2147483648);
assert.equal(normal(over), false);
const zero = euclideanRingInt.div(0)(-5);
assert.equal(inverse(zero), -Infinity);
assert.equal(inverse(zero + 0), Infinity);
