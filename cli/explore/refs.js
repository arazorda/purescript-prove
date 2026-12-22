// Finds where JavaScript makes, reads and writes a `Ref`, and has it say so.
//
// In `Effect.Ref` that is easy to see, but `purs-backend-es` puts what `Ref` does where it is
// used. A `Ref` is then one of these:
//
//     const ref = {value: 0};  ref.value;  ref.value = 1;
//     let ref = 0;             ref;        ref = 1;
//
// The first looks like a record with only a `value`, and what reads it like what reads any
// `value`. All of them count, as records are never written and so are in nobody's way. The
// second is only of interest if a function inside of the one that made it uses it, as that may
// run in a later step.
import { parse } from "acorn";

const isFunction = (node) => /Function/.test(node.type);
const isValue = (node) => node.type === "MemberExpression" && !node.computed && node.property.name === "value";
const isRef = (node) => node.properties.length === 1 && node.properties[0].type === "Property" && !node.properties[0].computed && node.properties[0].key.name === "value";

class Unknown extends Error {}

// What can't change anything by itself. Others can also hold any of these.
const plain = new Set(
  `
  ArrayExpression BinaryExpression CallExpression ConditionalExpression DoWhileStatement EmptyStatement
  ExpressionStatement IfStatement Literal LogicalExpression NewExpression Program ReturnStatement
  SequenceExpression SpreadElement SwitchCase TemplateElement TemplateLiteral ThrowStatement TryStatement
  WhileStatement
  `.trim().split(/\s+/),
);

// Returns the new source, or nothing if something changes that this doesn't know. With
// `objects`, it lets other fields be written.
export const watchRefs = (source, module, { objects = false } = {}) => {
  const edits = [];
  const variables = [];
  const put = (at, text, variable) => edits.push({ at, text, variable });
  // Does the inner ones in between, so that they also end up in between.
  const around = (node, before, after, inner, variable) => {
    put(node.start, before, variable);
    inner();
    put(node.end, after, variable);
  };

  const declare = (scope, id, watchable, by) => {
    if (id.type !== "Identifier") throw new Unknown();
    const variable = { watchable, by, shared: false, changes: false };
    variables.push(variable);
    scope.names.set(id.name, variable);
  };
  const open = (outer, by, statements) => {
    const scope = { outer, by, names: new Map() };
    for (const statement of statements) {
      const node = statement.type === "ExportNamedDeclaration" ? statement.declaration : statement;
      if (node?.type === "VariableDeclaration") for (const { id } of node.declarations) declare(scope, id, node.kind === "let", by);
      if (node?.type === "FunctionDeclaration") declare(scope, node.id, false, by);
    }
    return scope;
  };
  const find = (scope, name) => {
    for (; scope; scope = scope.outer) if (scope.names.has(name)) return scope.names.get(name);
  };
  const use = (scope, name, changes) => {
    const variable = find(scope, name);
    if (!variable && changes) throw new Unknown();
    if (variable && variable.by !== scope.by) variable.shared = true;
    if (variable && changes) variable.changes = true;
    return variable;
  };
  const cell = (name) => `${name}$cell`;

  const all = (nodes, scope) => nodes.forEach((node) => node && visit(node, scope));

  const visit = (node, scope) => {
    if (isFunction(node)) {
      if (node.async || node.generator) throw new Unknown();
      const inner = { outer: scope, by: node, names: new Map() };
      for (const param of node.params) declare(inner, param, false, node);
      return visit(node.body, inner);
    }
    switch (node.type) {
      case "ImportDeclaration":
      case "ExportAllDeclaration":
      case "BreakStatement":
      case "ContinueStatement":
        return;
      case "ExportNamedDeclaration":
        return all([node.declaration], scope);
      case "LabeledStatement":
        return visit(node.body, scope);
      case "BlockStatement":
        return all(node.body, open(scope, scope.by, node.body));
      case "SwitchStatement":
        visit(node.discriminant, scope);
        return all(node.cases, open(scope, scope.by, node.cases.flatMap((c) => c.consequent)));
      case "CatchClause": {
        const inner = { outer: scope, by: scope.by, names: new Map() };
        if (node.param) declare(inner, node.param, false, scope.by);
        return visit(node.body, inner);
      }
      case "ForStatement":
        scope = open(scope, scope.by, [node.init].filter(Boolean));
        return all([node.init, node.test, node.update, node.body], scope);
      case "ForOfStatement": {
        if (node.await || node.left.type !== "VariableDeclaration" || node.left.kind === "var") throw new Unknown();
        const inner = { outer: scope, by: scope.by, names: new Map() };
        for (const { id } of node.left.declarations) declare(inner, id, false, scope.by);
        return all([node.right, node.body], inner);
      }
      case "VariableDeclaration":
        for (const { id, init, end } of node.declarations) {
          all([init], scope);
          if (node.kind === "let") put(end, `, ${cell(id.name)} = $.cell("${module} ${id.start}")`, find(scope, id.name));
        }
        return;
      case "Identifier": {
        const variable = use(scope, node.name, false);
        if (variable) around(node, `($.touch(${cell(node.name)}, false), `, ")", () => {}, variable);
        return;
      }
      case "UpdateExpression":
        if (node.argument.type !== "Identifier") throw new Unknown();
        // It is never one of ours.
        use(scope, node.argument.name, true).watchable = false;
        return;
      case "UnaryExpression":
        if (node.operator === "delete" && !objects) throw new Unknown();
        return visit(node.argument, scope);
      case "AssignmentExpression": {
        const { left, right } = node;
        if (node.operator !== "=") throw new Unknown();
        if (left.type === "Identifier") {
          const variable = use(scope, left.name, true);
          return around(node, `($.touch(${cell(left.name)}, true), `, ")", () => visit(right, scope), variable);
        }
        if (left.type !== "MemberExpression") throw new Unknown();
        if (isValue(left)) around(left.object, "$.write(", ")", () => visit(left.object, scope));
        else if (objects) all([left.object, left.computed && left.property], scope);
        else throw new Unknown();
        return visit(right, scope);
      }
      case "MemberExpression":
        if (isValue(node)) return around(node.object, "$.read(", ")", () => visit(node.object, scope));
        return all([node.object, node.computed && node.property], scope);
      case "ObjectExpression": {
        const inner = () => {
          for (const property of node.properties) {
            if (property.type === "SpreadElement") visit(property, scope);
            else {
              if (property.computed) visit(property.key, scope);
              if (property.shorthand) put(property.start, `${property.key.name}: `, find(scope, property.key.name));
              visit(property.value, scope);
            }
          }
        };
        return isRef(node) ? around(node, "$.made(", `, "${module} ${node.start}")`, inner) : inner();
      }
    }
    if (!plain.has(node.type)) throw new Unknown();
    for (const value of Object.values(node)) {
      if (Array.isArray(value)) all(value, scope);
      else if (typeof value?.type === "string") visit(value, scope);
    }
  };

  try {
    const { body } = parse(source, { ecmaVersion: "latest", sourceType: "module" });
    all(body, open(undefined, undefined, body));
    if (variables.some((v) => v.shared && v.changes && !v.watchable)) return;
    const kept = edits.filter(({ variable }) => !variable || (variable.shared && variable.changes));
    let result = "";
    let done = 0;
    for (const { at, text } of kept.sort((a, b) => a.at - b.at)) {
      result += source.slice(done, at) + text;
      done = at;
    }
    return result + source.slice(done);
  } catch (error) {
    if (!(error instanceof Unknown || error instanceof SyntaxError)) throw error;
  }
};
