// Has the JavaScript that keeps something between two steps say when it reads or writes it,
// so that orders.js knows which steps make no difference to each other.
import { registerHooks } from "node:module";
import { fileURLToPath } from "node:url";
import { isFromBackend } from "./backend.js";
import { instrument } from "./instrument.js";
import { watchRefs } from "./refs.js";

// JavaScript in which nothing outlives a step, or only in the clock, random numbers and
// what else orders.js replaces.
const harmless = new Set(
  `
  Control.Apply Control.Bind Control.Extend Control.Monad.ST.Internal Control.Monad.ST.Uncurried
  Data.Argonaut.Core Data.Argonaut.Parser Data.Array Data.Array.NonEmpty.Internal Data.Array.ST
  Data.Array.ST.Partial Data.Bounded Data.Date Data.DateTime Data.DateTime.Instant Data.Enum
  Data.Eq Data.EuclideanRing Data.Foldable Data.Function.Uncurried Data.Functor
  Data.FunctorWithIndex Data.HeytingAlgebra Data.Int Data.Int.Bits Data.JSDate Data.Lazy
  Data.Nullable Data.Number Data.Number.Format Data.Ord Data.Reflectable Data.Ring
  Data.Semigroup Data.Semiring Data.Show Data.Show.Generic Data.String.CodePoints
  Data.String.CodeUnits Data.String.Common Data.String.Regex Data.String.Unsafe Data.Symbol
  Data.Traversable Data.Unfoldable Data.Unfoldable1 Data.Unit Effect Effect.Console
  Effect.Exception Effect.Now Effect.Random Effect.Uncurried Effect.Unsafe Foreign
  Foreign.Index Foreign.Keys Foreign.Object Foreign.Object.ST Foreign.Object.ST.Unsafe
  Foreign.Object.Unsafe Partial Partial.Unsafe Proof.Concurrent Proof.Database Proof.Network Record.Builder
  Record.Unsafe Record.Unsafe.Union Unsafe.Coerce Unsafe.Reference
  `.split(/\s+/),
);

// The modules that may keep something nobody watches.
export const unwatched = [];

const folders = new Map();
const fromBackend = (url) => {
  const folder = new URL("..", url).href;
  if (!folders.has(folder)) folders.set(folder, isFromBackend(fileURLToPath(folder)));
  return folders.get(folder);
};

// Nothing if there is nothing to watch, and otherwise how to change the source for that.
const watching = (url) => {
  const [module, file] = url.split("/").slice(-2);
  const byAst = (source) => instrument(module, source);
  const byRefs = (options) => (source) => watchRefs(source, module, options);
  if (file === "foreign.js") {
    if (module === "Effect.Ref") return byRefs();
    // What `ST` has as a `Ref` looks the same after `purs-backend-es`.
    if (module === "Control.Monad.ST.Internal" && fromBackend(url)) return byRefs();
    return harmless.has(module) ? undefined : byAst;
  }
  if (file !== "index.js") return;
  // The objects are those of `ST`. For what of that lasts, see backend.js.
  if (fromBackend(url)) return byRefs({ objects: true });
  return module === "Control.Monad.ST.Global" ? byAst : undefined;
};

registerHooks({
  load(url, context, next) {
    const loaded = next(url, context);
    const watch = watching(url);
    if (!watch) return loaded;
    const source = watch(String(loaded.source));
    if (source) return { ...loaded, source: `const $ = globalThis[Symbol.for("purs-prove.explorer")];\n${source}` };
    unwatched.push(url.split("/").at(-2));
    return loaded;
  },
});
