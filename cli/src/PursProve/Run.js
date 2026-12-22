import { spawnSync } from "node:child_process";
import { existsSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

export const runImpl = (program, args) => {
  const { error, status, stdout, stderr } = spawnSync(program, args, { encoding: "utf8", maxBuffer: 1 << 28 });
  if (error) throw new Error(`Can't run ${program}: ${error.message}`);
  return { status: status ?? 1, stdout, stderr };
};

export const packageRoot = () => {
  let dir = dirname(fileURLToPath(import.meta.url));
  while (!existsSync(join(dir, "lean-toolchain"))) dir = dirname(dir);
  return dir;
};
