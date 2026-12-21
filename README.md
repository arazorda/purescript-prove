# purescript-prove

Write proofs about PureScript code in PureScript.

```purescript
module Lists.Proofs where

import Lists (List(..), append)
import Proof (Theorem, by, qed, theorem, (===))

appendNil :: forall a. List a -> Theorem
appendNil xs = theorem (append xs Nil === xs) case xs of
  Nil -> qed
  Cons _ rest -> by [ appendNil rest ]
```

`purs-prove` compiles your project, translates the theorems and the code they
mention from the compiler's own output, and has [Lean](https://lean-lang.org)
check them. There is no second copy of the code, so nothing can drift. You never
write Lean, and errors point at your `.purs` files:

```
FAILED  Lists.Proofs.appendNil

src/Lists/Proofs.purs:9:18  Lists.Proofs.appendNil
    not proved. What is left to show:
    ⊢ rest = Cons a✝ rest
```

## Setup

You need `purs`, `spago` and [`elan`](https://lean-lang.org/install), which installs
the right Lean by itself.

This isn't published yet, so build a checkout and point your project at it:

```sh
npm install && npm run build
```

```yaml
# spago.yaml
workspace:
  extraPackages:
    prove:
      path: ../purescript-prove/lib
```

Then run this in your project:

```sh
node ../purescript-prove/bin/purs-prove.js
```

It exits with 1 if any theorem isn't proved. Pass module names to check only those,
and `--help` for the options.

## Writing theorems

A theorem is a function. Its arguments are what it holds for, so it is proved for
every value of them.

| Laws | |
|---|---|
| `a === b` | Both sides are always equal |
| `holds b` | A `Boolean` is always `true` |
| `p ==> q` | Whenever `p` holds, so does `q` |

| Proofs | |
|---|---|
| `qed` | Follows from the definitions |
| `by [ lemma x, ... ]` | Follows from these theorems |
| `case x of ...` | One proof per case |

A theorem that uses itself on a smaller part of an argument is a proof by induction.

- **Keep theorems in their own modules** (`Order.Proofs` for `Order`). Your app never
  imports them, so they stay out of the bundle.
- **Export what your proofs reach**, including constructors. The compiler doesn't
  say what type a private function has.
- **A law can be too weak.** An `append` that drops elements is still associative.

See [examples](examples/src) for more, and [bogus](bogus/src/Bogus) for what gets
rejected.

## What works

Data types, newtypes, closed records, pattern matching with guards, recursion, mutual
recursion, type classes and their instances, `Int`, `Boolean`, `String`, `Char`, array
literals, and library code such as `Maybe`, `Either` and `Tuple`.

`Int` behaves as it does in JavaScript: it wraps at 32 bits, so `n + 1 > n` is
rejected.

These aren't supported yet. A theorem that reaches one fails and says why:

- `Number`, `Effect`, `Aff`, and foreign functions outside Prelude's basics
- local recursive functions (`go` in a `where`), and private functions. Much of
  `Data.List` uses these
- functions over open records, and mutually recursive data types
- recursion that counts an `Int` down

## What you trust

- The translation, in [cli/src/PursProve](cli/src/PursProve), and its models of
  Prelude's foreign functions, in [Lean.purs](cli/src/PursProve/Lean.purs)
- The PureScript compiler, and Lean's checker
- That the program has enough stack and memory

## Development

```sh
npm test        # examples pass, bogus theorems fail, and Lean's Int agrees with JavaScript
npm run prove   # check the examples
npm run format
```
