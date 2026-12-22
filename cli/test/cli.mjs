// Runs the checker on the examples, which all hold, and on the bogus theorems and checks,
// which don't.
import assert from "node:assert/strict";
import { execFile } from "node:child_process";
import { globSync } from "node:fs";
import { test } from "node:test";

const run = (output, ...args) =>
  new Promise((done) => {
    execFile("node", ["bin/purs-prove.js", "--output", `.purs-prove/${output}`, ...args], (error, stdout, stderr) => {
      const named = (verdict) => stdout.split("\n").filter((l) => l.startsWith(verdict)).map((l) => l.split(/\s+/)[1]);
      done({ status: error?.code ?? 0, text: stdout + stderr, proved: named("PROVED"), checked: named("CHECKED"), sampled: named("SAMPLED"), failed: named("FAILED") });
    });
  });
const modulesIn = (folder) => globSync("**/*.purs", { cwd: folder }).map((file) => file.slice(0, -5).replaceAll("/", "."));

test("bin", { concurrency: true }, async (t) => {
  await Promise.all([
    t.test("every example holds, and what is proved about them is true in JavaScript", async () => {
      const { status, text } = await run("test-examples", "-p", "prove-examples");
      assert.equal(status, 0, text);
      for (const name of modulesIn("examples/src")) {
        const module = await import(`../../.purs-prove/test-examples/${name}/index.js`);
        for (const [fact, value] of Object.entries(module)) assert.notEqual(value, false, `${name}.${fact}`);
      }
    }),
    t.test("nothing bogus passes, and something in each module fails", async () => {
      const { proved, checked, sampled, failed, text } = await run("test-bogus", "-p", "prove-bogus", "--states", "2000", "--orders", "2000");
      assert.deepEqual([...proved, ...checked, ...sampled], ["Bogus.Conjured.vacuous", "Bogus.Loops.fromNever", "Bogus.Private.visible"], text);
      for (const name of modulesIn("bogus/src")) assert(failed.some((f) => f.startsWith(`${name}.`)), `nothing failed in ${name}`);
    }),
    t.test("random runs are only taken when asked for", async () => {
      const { sampled, text } = await run("test-samples", "-p", "prove-bogus", "--states", "2000", "--orders", "2000", "--samples", "50", "Bogus.Large");
      assert.deepEqual(sampled, ["Bogus.Large.counters", "Bogus.Large.crowd"], text);
    }),
  ]);
});
