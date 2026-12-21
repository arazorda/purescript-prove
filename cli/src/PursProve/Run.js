import { spawnSync } from "node:child_process";
import { existsSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

export const runImpl = (program, args) => {
  const r = spawnSync(program, args, { encoding: "utf8", maxBuffer: 1 << 28 });
  const missing = r.error?.code === "ENOENT";
  if (r.error && !missing) throw r.error;
  return { status: missing ? 127 : r.status ?? 1, stdout: r.stdout ?? "", stderr: r.stderr ?? "" };
};

export const packageRoot = () => {
  let dir = dirname(fileURLToPath(import.meta.url));
  while (!existsSync(join(dir, "lean-toolchain")) && dirname(dir) !== dir) dir = dirname(dir);
  return dir;
};
