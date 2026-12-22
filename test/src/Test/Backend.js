import { parse } from "acorn";
import { execFileSync } from "node:child_process";
import { chmodSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { pathToFileURL } from "node:url";

const load = (file) => import(pathToFileURL(resolve("cli/explore", file)));
const { build } = await load("backend.js");
const { watchRefs } = await load("refs.js");

const output = ".purs-prove/test-backend";

export const compile = (sources) => () => void execFileSync("purs", ["compile", "--codegen", "corefn,js", "--output", output, ...sources], { stdio: "ignore" });

export const buildImpl = (modules) => () => build(output, modules.map((module) => ({ module, name: "main" })), []);

export const pretendingImpl = (version) => (run) => async () => {
  const folder = mkdtempSync(join(tmpdir(), "purs-prove-"));
  const { PATH } = process.env;
  const program = join(folder, "purs-backend-es");
  writeFileSync(program, `#!/bin/sh\necho ${version}\n`);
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
