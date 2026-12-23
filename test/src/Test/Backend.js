import { parse } from "acorn";
import { execFileSync } from "node:child_process";
import { chmodSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { pathToFileURL } from "node:url";

const load = (file) => import(pathToFileURL(resolve("cli/explore", file)));
const { build } = await load("backend.js");
const { instrument } = await load("instrument.js");
const { watchRefs } = await load("refs.js");

const output = ".purs-prove/test-backend";

export const compile = (sources) => () => void execFileSync("purs", ["compile", "--codegen", "corefn,js", "--output", output, ...sources], { stdio: "ignore" });

export const buildImpl = (modules) => () => build(output, modules.map((module) => ({ module, name: "main" })), []);

export const pretendingImpl = (version) => (run) => async () => {
  const folder = mkdtempSync(join(tmpdir(), "purs-prove-"));
  const { PATH } = process.env;
  const program = join(folder, "purs-backend-es");
  writeFileSync(program, "#!/bin/sh\nif [ \"$1\" = --version ]; then echo " + version + "; else mkdir -p \"$5\"; touch \"$5/runtime.js\"; fi\n");
  chmodSync(program, 0o755);
  process.env.PATH = `${folder}:${PATH}`;
  try {
    return await run();
  } finally {
    process.env.PATH = PATH;
    rmSync(folder, { recursive: true });
  }
};

export const isKnown = (source) => {
  const watched = watchRefs(source, "M", { objects: true });
  if (watched === undefined) return false;
  parse(watched, { ecmaVersion: "latest", sourceType: "module" });
  return true;
};

const countOf = (text, pattern) => (text.match(pattern) ?? []).length;

export const checkAstInstrumentation = (module) => (file) => () => {
  const source = readFileSync(join(output, module, file), "utf8");
  const original = instrument(module, source);
  if (!original) return "failed to instrument original source";
  parse(original, { ecmaVersion: "latest", sourceType: "module" });

  // Reformat with different whitespace, newlines, and inline comments.
  const reformatted = source
    .replace(/\{/g, " /* open */ {\n  ")
    .replace(/\}/g, "\n  /* close */ }")
    .replace(/;/g, " /* semi */ ;");
  const changed = instrument(module, reformatted);
  if (!changed) return "failed to instrument reformatted source";
  parse(changed, { ecmaVersion: "latest", sourceType: "module" });

  if (countOf(original, /\$\.cell\(/g) !== countOf(changed, /\$\.cell\(/g)) return "cell count changed after reformatting";
  if (countOf(original, /\$\.touch\(/g) !== countOf(changed, /\$\.touch\(/g)) return "touch count changed after reformatting";
  if (instrument(module, "export const unrelated = 1;") !== undefined) return "accepted unrecognizable code";
  if (instrument(module, "export const =") !== undefined) return "accepted syntax error";
  if (instrument("Unknown.Module", source) !== undefined) return "accepted unknown module";
  return "";
};
