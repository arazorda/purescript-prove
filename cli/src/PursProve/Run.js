import { spawn, spawnSync } from "node:child_process";
import { existsSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

export const runImpl = (program, args) => {
  const r = spawnSync(program, args, { encoding: "utf8", maxBuffer: 1 << 28 });
  const missing = r.error?.code === "ENOENT";
  if (r.error && !missing) throw r.error;
  return { status: missing ? 127 : r.status ?? 1, stdout: r.stdout ?? "", stderr: r.stderr ?? "" };
};

export const runAllImpl = (commands, done) => {
  const results = commands.map(() => null);
  commands.forEach(({ program, args }, i) => {
    const result = { status: 1, stdout: "", stderr: "" };
    const child = spawn(program, args, { stdio: ["ignore", "pipe", "pipe"] });
    const finish = (status) => {
      if (results[i]) return;
      results[i] = { ...result, status };
      if (results.every(Boolean)) done(results);
    };
    for (const name of ["stdout", "stderr"]) child[name].setEncoding("utf8").on("data", (text) => (result[name] += text));
    child.on("error", (e) => finish(e.code === "ENOENT" ? 127 : 1));
    child.on("close", (status) => finish(status ?? 1));
  });
};

export const packageRoot = () => {
  let dir = dirname(fileURLToPath(import.meta.url));
  while (!existsSync(join(dir, "lean-toolchain")) && dirname(dir) !== dir) dir = dirname(dir);
  return dir;
};
