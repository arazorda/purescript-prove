// Instruments the JavaScript of known runtime modules (`Effect.Aff`, `Effect.AVar`,
// `Control.Monad.ST.Global`) using Acorn AST matching, so `orders.js` sees their shared
// mutable state without relying on formatting-sensitive regexes.
import { parse } from "acorn";

const isId = (node, name) => node?.type === "Identifier" && node.name === name;
const isLit = (node, value) => node?.type === "Literal" && node.value === value;
const isMember = (node, object, property, computed = false) =>
  node?.type === "MemberExpression" && node.computed === computed && isId(node.object, object) && isId(node.property, property);
const isThisMember = (node, property) =>
  node?.type === "MemberExpression" && !node.computed && node.object.type === "ThisExpression" && isId(node.property, property);
const isUpdate = (node, operator, name) => node?.type === "UpdateExpression" && node.operator === operator && isId(node.argument, name);
const isDelete = (node, object, property) => node?.type === "UnaryExpression" && node.operator === "delete" && isMember(node.argument, object, property, true);
const isBin = (node, operator, left, right) => node?.type === "BinaryExpression" && node.operator === operator && left(node.left) && right(node.right);
const isVarDecl = (node, name, init) =>
  node?.type === "VariableDeclaration" && node.declarations.length === 1 && isId(node.declarations[0].id, name) && (!init || init(node.declarations[0].init));
const isCall = (node, callee, ...args) =>
  node?.type === "CallExpression" && callee(node.callee) && node.arguments.length === args.length && args.every((arg, i) => arg(node.arguments[i]));
const firstStmt = (node) => (node?.type === "BlockStatement" ? node.body[0] : node);
const isStatementList = (node) => node?.type === "BlockStatement" || node?.type === "Program" || node?.type === "SwitchCase";

// Walks an Acorn AST, passing each node along with its parent and next sibling statement (if any).
const walk = (node, visit, parent = null, next = null) => {
  if (!node || typeof node.type !== "string") return;
  visit(node, parent, next);
  for (const key of Object.keys(node)) {
    if (key === "type" || key === "start" || key === "end") continue;
    const value = node[key];
    if (Array.isArray(value)) {
      for (let i = 0; i < value.length; i++) walk(value[i], visit, node, value[i + 1] ?? null);
    } else if (value && typeof value.type === "string") {
      walk(value, visit, node, null);
    }
  }
};

// Collects edits for a list of rules, requiring each rule to match its exact expected count.
const applyRules = (source, root, rules) => {
  const edits = [];
  const put = (start, end, text) => edits.push({ start, end, text });
  const before = (node, parent, text) => {
    if (isStatementList(parent)) put(node.start, node.start, text);
    else {
      put(node.start, node.start, `{ ${text}`);
      put(node.end, node.end, " }");
    }
  };
  const after = (node, text) => put(node.end, node.end, text);
  const bodyStart = (fn, text) => put(fn.body.start + 1, fn.body.start + 1, ` ${text}`);
  const replace = (node, text) => put(node.start, node.end, text);
  const helpers = { before, after, bodyStart, replace };

  const counts = rules.map(() => 0);
  walk(root, (node, parent, next) => {
    for (let i = 0; i < rules.length; i++) {
      if (rules[i].match(node, parent, next, helpers)) counts[i]++;
    }
  });
  if (rules.some((rule, i) => counts[i] !== rule.count)) return undefined;

  edits.sort((a, b) => a.start - b.start || a.end - b.end);
  let result = "";
  let done = 0;
  for (const { start, end, text } of edits) {
    if (start < done) return undefined;
    result += source.slice(done, start) + text;
    done = end;
  }
  return result + source.slice(done);
};

const findFunction = (ast, name) => {
  const found = [];
  walk(ast, (node) => {
    if (node.type === "FunctionDeclaration" && isId(node.id, name)) found.push(node);
  });
  return found.length === 1 ? found[0] : undefined;
};

const nodesOf = (root) => {
  const set = new Set();
  walk(root, (n) => set.add(n));
  return set;
};

const touch = (cell) => `$.touch(${cell}, true); `;

const instrumentAVar = (source, ast) => {
  const ctor = findFunction(ast, "AVar");
  if (!ctor) return undefined;
  const cellTouch = touch("avar.cell");
  const exported = new Set();
  for (const stmt of ast.body) {
    if (stmt.type === "ExportNamedDeclaration" && stmt.declaration?.type === "FunctionDeclaration") {
      const fn = stmt.declaration;
      if (fn.id.name.startsWith("_") && fn.params.some((p) => isId(p, "avar"))) exported.add(fn);
    }
  }
  const withinExported = new Set();
  for (const fn of exported) walk(fn, (n) => withinExported.add(n));
  const withinCtor = nodesOf(ctor);

  return applyRules(source, ast, [
    {
      count: 1,
      match(node, parent, _next, { before }) {
        if (!withinCtor.has(node) || node.type !== "ExpressionStatement") return false;
        const { expression: e } = node;
        if (e.type !== "AssignmentExpression" || e.operator !== "=" || !isThisMember(e.left, "draining") || !isLit(e.right, false)) return false;
        before(node, parent, "this.cell = $.cell(); ");
        return true;
      },
    },
    {
      count: 8,
      match(node, _parent, _next, { bodyStart }) {
        if (!exported.has(node)) return false;
        const ret = node.body.body.find((s) => s.type === "ReturnStatement");
        const inner = ret?.argument;
        if (inner?.type !== "FunctionExpression" || inner.params.length !== 0 || inner.body.type !== "BlockStatement") return false;
        bodyStart(inner, cellTouch);
        return true;
      },
    },
    {
      count: 3,
      match(node, parent, _next, { before }) {
        if (!withinExported.has(node) || node.type !== "ExpressionStatement") return false;
        if (!isCall(node.expression, (c) => isMember(c, "AVar", "deleteCell"), (a) => isId(a, "cell"))) return false;
        before(node, parent, cellTouch);
        return true;
      },
    },
  ]);
};

const instrumentAff = (source, ast) => {
  const supervisorFn = findFunction(ast, "Supervisor");
  const fiberFn = findFunction(ast, "Fiber");
  const runParFn = findFunction(ast, "runPar");
  if (!supervisorFn || !fiberFn || !runParFn) return undefined;

  const inSup = nodesOf(supervisorFn);
  const inFib = nodesOf(fiberFn);
  const inPar = nodesOf(runParFn);

  const supTouch = touch("supervised");
  const fibTouch = touch("fiber$");
  const parTouch = touch("tree$");

  const isCountZero = (node) => isBin(node, "===", (l) => isId(l, "count"), (r) => isLit(r, 0));

  return applyRules(source, ast, [
    // Supervisor
    {
      count: 1,
      match(node, parent, next, { before }) {
        if (!inSup.has(node)) return false;
        if (!isVarDecl(node, "fibers", (v) => v?.type === "ObjectExpression" && v.properties.length === 0)) return false;
        if (!isVarDecl(next, "fiberId", (v) => isLit(v, 0))) return false;
        before(node, parent, "var supervised = $.cell(); ");
        return true;
      },
    },
    {
      count: 1,
      match(node, parent, _next, { before }) {
        if (!inSup.has(node) || !isVarDecl(node, "fid", (v) => isUpdate(v, "++", "fiberId"))) return false;
        before(node, parent, supTouch);
        return true;
      },
    },
    {
      count: 1,
      match(node, parent, next, { before }) {
        if (!inSup.has(node) || node.type !== "ExpressionStatement" || !isUpdate(node.expression, "--", "count")) return false;
        if (next?.type !== "ExpressionStatement" || !isDelete(next.expression, "fibers", "fid")) return false;
        before(node, parent, supTouch);
        return true;
      },
    },
    {
      count: 1,
      match(node, parent, _next, { before }) {
        if (!inSup.has(node) || node.type !== "ReturnStatement" || !isCountZero(node.argument)) return false;
        before(node, parent, supTouch);
        return true;
      },
    },
    {
      count: 1,
      match(node, parent, _next, { before }) {
        if (!inSup.has(node) || node.type !== "IfStatement" || !isCountZero(node.test)) return false;
        const first = firstStmt(node.consequent);
        if (first?.type !== "ReturnStatement" || !isCall(first.argument, (c) => isId(c, "cb"))) return false;
        before(node, parent, supTouch);
        return true;
      },
    },
    {
      count: 1,
      match(node, parent, _next, { before }) {
        if (!inSup.has(node) || node.type !== "ExpressionStatement" || !isDelete(node.expression, "kills", "fid")) return false;
        before(node, parent, supTouch);
        return true;
      },
    },

    // Fiber
    {
      count: 1,
      match(node, _parent, _next, { after }) {
        if (!inFib.has(node) || !isVarDecl(node, "runTick", (v) => isLit(v, 0))) return false;
        after(node, " var fiber$ = $.cell(); var context$ = $.context();");
        return true;
      },
    },
    {
      count: 1,
      // Whoever wakes a fiber, it goes on in the process that it was started in.
      match(node, parent, _next, { before, bodyStart, replace }) {
        if (!inFib.has(node) || node.type !== "FunctionDeclaration" || !isId(node.id, "run")) return false;
        if (node.params.length !== 1 || !isId(node.params[0], "localRunTick")) return false;
        before(node, parent, "function run(localRunTick) { $.within(context$, function () { run$(localRunTick); }); } ");
        replace(node.id, "run$");
        bodyStart(node, fibTouch);
        return true;
      },
    },
    {
      count: 1,
      match(node, parent, _next, { before }) {
        if (!inFib.has(node) || node.type !== "IfStatement") return false;
        if (!isBin(node.test, "!==", (l) => isId(l, "runTick"), (r) => isId(r, "localRunTick"))) return false;
        before(node, parent, fibTouch);
        return true;
      },
    },
    {
      count: 2,
      match(node, parent, _next, { before }) {
        if (!inFib.has(node) || node.type !== "IfStatement") return false;
        if (!isBin(node.test, "===", (l) => isId(l, "status"), (r) => isId(r, "COMPLETED"))) return false;
        before(node, parent, fibTouch);
        return true;
      },
    },
    {
      count: 1,
      match(node, parent, _next, { before }) {
        if (!inFib.has(node) || node.type !== "IfStatement") return false;
        if (!isBin(node.test, "!==", (l) => isId(l, "joins"), (r) => isLit(r, null))) return false;
        before(node, parent, fibTouch);
        return true;
      },
    },
    {
      count: 1,
      match(node, parent, _next, { before }) {
        if (!inFib.has(node) || node.type !== "ReturnStatement") return false;
        if (!isBin(node.argument, "===", (l) => isId(l, "status"), (r) => isId(r, "SUSPENDED"))) return false;
        before(node, parent, fibTouch);
        return true;
      },
    },
    {
      count: 1,
      match(node, parent, _next, { before }) {
        if (!inFib.has(node) || node.type !== "IfStatement") return false;
        if (!isBin(node.test, "===", (l) => isId(l, "status"), (r) => isId(r, "SUSPENDED"))) return false;
        const inner = firstStmt(node.consequent);
        if (inner?.type !== "IfStatement" || inner.test.type !== "UnaryExpression" || inner.test.operator !== "!") return false;
        if (!isCall(inner.test.argument, (c) => isMember(c, "Scheduler", "isDraining"))) return false;
        before(node, parent, fibTouch);
        return true;
      },
    },

    // runPar
    {
      count: 1,
      match(node, parent, _next, { before }) {
        if (!inPar.has(node) || !isVarDecl(node, "early", (v) => v !== null)) return false;
        before(node, parent, "var tree$ = $.cell(); ");
        return true;
      },
    },
    {
      count: 1,
      match(node, parent, next, { before }) {
        if (!inPar.has(node) || node.type !== "ExpressionStatement" || !isUpdate(node.expression, "--", "count")) return false;
        if (next?.type !== "IfStatement" || !isCountZero(next.test)) return false;
        const first = firstStmt(next.consequent);
        if (first?.type !== "ExpressionStatement") return false;
        if (!isCall(first.expression, (c) => isCall(c, (fn) => isId(fn, "cb"), (a) => isId(a, "result")))) return false;
        before(node, parent, parTouch);
        return true;
      },
    },
    {
      count: 2,
      match(node, parent, _next, { before }) {
        if (!inPar.has(node) || node.type !== "ExpressionStatement" || !isDelete(node.expression, "kills", "kid")) return false;
        before(node, parent, parTouch);
        return true;
      },
    },
    {
      count: 1,
      match(node, parent, _next, { before }) {
        if (!inPar.has(node) || node.type !== "ExpressionStatement") return false;
        const e = node.expression;
        if (e.type !== "UnaryExpression" || e.operator !== "delete") return false;
        const m = e.argument;
        if (m.type !== "MemberExpression" || !m.computed || !isId(m.object, "fibers") || !isMember(m.property, "fiber", "_1")) return false;
        before(node, parent, parTouch);
        return true;
      },
    },
    {
      count: 1,
      match(node, parent, next, { before }) {
        if (!inPar.has(node) || node.type !== "ExpressionStatement") return false;
        const e = node.expression;
        if (e.type !== "AssignmentExpression" || e.operator !== "=" || !isId(e.left, "interrupt")) return false;
        if (!isCall(e.right, (c) => isMember(c, "util", "left"), (a) => isId(a, "error"))) return false;
        if (!isVarDecl(next, "innerKills")) return false;
        before(node, parent, parTouch);
        return true;
      },
    },
  ]);
};

// The one way for `ST` to last longer than a step.
const instrumentSTGlobal = (source, ast) =>
  applyRules(source, ast, [
    {
      count: 1,
      match(node, parent, _next, { replace }) {
        if (parent !== ast && parent?.type !== "ExportNamedDeclaration") return false;
        if (!isVarDecl(node, "toEffect", (v) => v !== null)) return false;
        replace(node, `${node.kind} toEffect = (run) => () => ($.touch("everything", true), run());`);
        return true;
      },
    },
  ]);

const instrumenters = {
  "Effect.AVar": instrumentAVar,
  "Effect.Aff": instrumentAff,
  "Control.Monad.ST.Global": instrumentSTGlobal,
};

// Instruments a known runtime module using Acorn AST matching, returning undefined if the
// module is unknown, fails to parse, or does not match the expected structural sites.
export const instrument = (module, source) => {
  const fn = instrumenters[module];
  if (!fn) return undefined;
  try {
    const ast = parse(source, { ecmaVersion: "latest", sourceType: "module" });
    return fn(source, ast);
  } catch (error) {
    if (error instanceof SyntaxError) return undefined;
    throw error;
  }
};
