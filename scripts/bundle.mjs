// Bundles the CLI from spago's output into dist/.
import { build } from "esbuild";
import { fileURLToPath } from "node:url";

const root = fileURLToPath(new URL("..", import.meta.url));

await build({
  stdin: { contents: 'import { main } from "./output/PursProve.Main/index.js";\nmain();\n', resolveDir: root },
  outfile: "dist/cli.js",
  bundle: true,
  platform: "node",
  format: "esm",
  absWorkingDir: root,
  logLevel: "warning",
});
