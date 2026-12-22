import { globSync } from "node:fs";
import { resolve } from "node:path";

export const modulesIn = (folder) => () => globSync("**/*.purs", { cwd: folder }).map((file) => file.slice(0, -5).replaceAll("/", "."));

export const falseIn = (folder) => (names) => async () => {
  const found = [];
  for (const name of names) {
    for (const [fact, value] of Object.entries(await import(resolve(folder, name, "index.js")))) if (value === false) found.push(`${name}.${fact}`);
  }
  return found;
};
