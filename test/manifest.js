// Run with --write after reviewing model, dependency or FFI changes.
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, readFileSync, writeFileSync } from "node:fs";
import assert from "node:assert/strict";

const digest = (data) => createHash("sha256").update(data).digest("hex");
const read = (path) => readFileSync(path, "utf8");
const run = (exe, ...args) => JSON.parse(execFileSync(exe, args, { maxBuffer: 1 << 26 }));
const graph = run("purs", "graph", ...run("spago", "sources", "--json"));
const models = ["Models", "Arithmetic", "Tactics"].map((name) => read("cli/lean/" + name + ".lean")).join("\n");
const declarations = [...models.matchAll(/^(?:@\[.*?\] )?(?:def|abbrev|opaque|inductive|structure) ((?:«[^»]*»|[\w.'])+)/gm)]
  .map((m) => m[1].replace(/[«»]/g, "")).sort();
const tests = read("test/models.js");
const modules = {};
for (const name of Object.keys(graph).sort()) {
  // Match the longest module prefix, including nested instance names.
  const covered = declarations.filter((d) => d.startsWith(name + ".") &&
    !Object.keys(graph).some((other) => other.startsWith(name + ".") && d.startsWith(other + ".")));
  if (!covered.length) continue;
  const { path } = graph[name];
  const foreign = path.replace(/\.purs$/, ".js");
  modules[name] = {
    package: path.match(/(?:^|\/)\.spago\/p\/([^/]+)\//)?.[1] ?? "workspace",
    source: digest(readFileSync(path)),
    foreign: existsSync(foreign) ? digest(readFileSync(foreign)) : null,
    differential: covered.filter((d) => tests.includes('"' + d + '":')),
  };
}
const manifest = { toolchain: read("cli/lean/lean-toolchain").trim(), digest: digest(models), modules, declarations };
const target = "cli/lean/manifest.json";
if (process.argv.includes("--write")) writeFileSync(target, JSON.stringify(manifest, null, 2) + "\n");
else assert.deepEqual(JSON.parse(read(target)), manifest, "Review changes and regenerate the model manifest with node test/manifest.js --write");
