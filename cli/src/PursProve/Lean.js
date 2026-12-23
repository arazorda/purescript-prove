import { createHash } from "node:crypto";
import { existsSync, readFileSync } from "node:fs";
import { join } from "node:path";

const digest = (data) => createHash("sha256").update(data).digest("hex");
export const fileDigest = (file) => () => digest(readFileSync(file));

export const readModels = (folder) => (modules) => () => {
  const read = (name) => readFileSync(join(folder, name), "utf8");
  const manifest = JSON.parse(read("manifest.json"));
  const models = ["Models", "Arithmetic", "Tactics"].map((name) => read(name + ".lean")).join("\n");
  const toolchain = read("lean-toolchain").trim();
  if (digest(models) !== manifest.digest || toolchain !== manifest.toolchain) throw new Error("Stale Lean model manifest");
  for (const { name, path } of modules) {
    const expected = manifest.modules[name];
    if (!expected) continue;
    const foreign = path.replace(/\.purs$/, ".js");
    if (fileDigest(path)() !== expected.source || (existsSync(foreign) ? fileDigest(foreign)() : null) !== expected.foreign) {
      throw new Error("Unverified implementation of " + name + " at " + path + ". Models tested with " + expected.package);
    }
  }
  return { models, toolchain, declarations: manifest.declarations };
};
