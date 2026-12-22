import { existsSync, globSync, readFileSync, rmSync, statSync } from "node:fs";
import { resolve } from "node:path";

export const modulesIn = (folder) => () =>
  globSync("**/*.purs", { cwd: folder }).map((file) => ({
    name: file.slice(0, -5).replaceAll("/", "."),
    checks: /^import Proof\.(Concurrent|Machine) /m.test(readFileSync(resolve(folder, file), "utf8")),
  }));

export const falseIn = (folder) => (names) => async () => {
  const found = [];
  for (const name of names) {
    for (const [fact, value] of Object.entries(await import(resolve(folder, name, "index.js")))) if (value === false) found.push(`${name}.${fact}`);
  }
  return found;
};

export const removeFile = (file) => () => rmSync(file, { force: true });

export const fileExists = (file) => () => existsSync(file);

export const fileMtime = (file) => () => statSync(file).mtimeMs;
