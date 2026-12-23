# purescript-prove

Write proofs about PureScript code in PureScript, check concurrent code in every order it
can run in, and check state machines in every state they can reach.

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

You need Node 22.15+, `purs`, `spago` and [`elan`](https://lean-lang.org/install), which installs
the right Lean by itself.

This isn't on npm yet, so install it from git. Its `prepare` script runs
`spago bundle -p prove-cli` (using `esbuild` from its `devDependencies`), so your
package manager has to allow lifecycle scripts during install:

```sh
npm install --save-dev --ignore-scripts=false github:arazorda/purescript-prove
```

With `pnpm`, approve its build scripts (e.g. `pnpm approve-builds`). With a package
manager that skips a git dependency's `devDependencies` when running `prepare` (such as
Bun), make sure `esbuild` is installed in your project or on `PATH`.

```yaml
# spago.yaml
package:
  dependencies: # and what you already have
    - prove
    - prove-aff
workspace:
  extraPackages:
    prove:
      git: https://github.com/arazorda/purescript-prove.git
      ref: main # or better, a commit
      subdir: packages/prove
    prove-aff:
      git: https://github.com/arazorda/purescript-prove.git
      ref: main
      subdir: packages/prove-aff
```

Each of these is a folder in [packages](packages). Take those you need:

| | |
|---|---|
| `prove` | Theorems |
| `prove-aff` | Concurrent programs |
| `prove-network` | Programs in several processes. Needs `prove-aff` |
| `prove-database` | Transactions, as in Postgres. Needs `prove-aff` and `prove-network` |
| `prove-turso` | Batches, as in Turso. Needs `prove-aff` and `prove-network` |
| `prove-queue` | At-least-once queues and versioned KV stores. Needs `prove-aff` and `prove-network` |
| `prove-machine` | State machines |

## Quick start

Say this is in your shop, in `src/Stock.purs`:

```purescript
module Stock where

import Prelude

import Effect.Aff (Aff)

data Coupon = NoCoupon | HalfPrice

price :: Coupon -> Int -> Int
price coupon full = case coupon of
  NoCoupon -> full
  HalfPrice -> full / 2

type Store = { read :: Aff Int, write :: Int -> Aff Unit }

-- | Takes one item, if there is one left.
buy :: Store -> Aff Boolean
buy store = do
  left <- store.read
  if left > 0 then true <$ store.write (left - 1)
  else pure false
```

`price` is pure, so you can prove something about it for every input. In
`src/Stock/Proofs.purs`:

```purescript
module Stock.Proofs where

import Prelude

import Proof (Theorem, holds, qed, theorem, (==>))
import Stock (Coupon(..), price)

neverMore :: Coupon -> Int -> Theorem
neverMore coupon full = theorem (holds (full >= 0) ==> holds (price coupon full <= full)) case coupon of
  NoCoupon -> qed
  HalfPrice -> qed
```

`buy` talks to a database, which it gets as an argument. Your app gives it the real one, and a
check a simple one. In `src/Stock/Checks.purs`, two people want the last item:

```purescript
module Stock.Checks where

import Prelude

import Control.Parallel (parallel, sequential)
import Effect.Class (liftEffect)
import Effect.Ref as Ref
import Proof.Concurrent (EveryOrder, anyTime, everyOrder)
import Stock (buy)

lastItem :: EveryOrder
lastItem = everyOrder do
  stock <- liftEffect (Ref.new 1)
  let
    store =
      { read: anyTime "reading" *> liftEffect (Ref.read stock)
      , write: \n -> anyTime "writing" *> liftEffect (Ref.write n stock)
      }
  bought <- sequential ({ a: _, b: _ } <$> parallel (buy store) <*> parallel (buy store))
  pure (not (bought.a && bought.b))
```

Now run `npx purs-prove` in your project:

```
PROVED  Stock.Proofs.neverMore
FAILED  Stock.Checks.lastItem

src/Stock/Checks.purs:11:1  Stock.Checks.lastItem
    false in this order:
      1. reading (number 1)
      2. reading (number 2)
      3. writing (number 1)
      4. writing (number 2)
```

Both read that there is one left, and both get it. If the store has a single `takeOne` instead,
for `UPDATE stock SET left = left - 1 WHERE left > 0`, the check passes.

It exits with 1 if anything fails, so in CI it is one more step. Pass module names to check
only those, and `--help` for the options.

## Running in CI

Use the same package selection and backend for inventory, checking and replay.

~~~sh
npx purs-prove -p my-app --list --json > inventory.json
npx purs-prove -p my-app --strict --jobs 4 --timeout 60000 --json > results.json
npx purs-prove -p my-app --check Cart.Checks.race --no-skip
npx purs-prove -p my-app --check Cart.Checks.race --replay 1,0
~~~

Compare the inventory against the names you expect in CI. Each result has a name, kind,
source path and position, verdict, reason, text, foreign assumptions, partial definitions
and an optional replay schedule. The report records the backend, limits, seed, settings,
stage timings in milliseconds, `compileHit` for PureScript and `cacheHits` for Lean
including the model. The top-level
`discovered`, `attempted` and `finished` count selected declarations, executions and
completed verdicts respectively. Inventory runs execute none. Limits, timeouts and
execution errors leave work unfinished. State results also give the numbers of states
discovered and fully expanded during the exhaustive phase.

`--strict` combines `--fail-on-sampled`, `--fail-on-assumptions` and `--fail-on-partial`.
Repeat `--allow Module.function` for individual foreign or partial dependencies you accept.
Policy failures appear in `rejected`. Exit 0 means success, 1 a failed obligation or policy,
and 2 a CLI or build error. Interruption is reported as `cancelled` in JSON mode.

Every invocation discovers the current module graph. The CLI skips compilation when
the compiler version, live sources, foreign JavaScript, opened copies and generated
artifacts match the previous run. It still runs every selected runtime check.

`--jobs` limits the combined number of Lean processes and check workers. With more
than one slot, proofs and checks can overlap, so stage times can add up to more than
the elapsed time. Past durations help start longer checks first. Reports stay in
discovery order.
`--timeout` is per worker in milliseconds and defaults to 0 (disabled). Concurrent runs
need distinct `--output` directories. If a hard kill leaves `.prove/writer.lock`, check
the PID in the lock and any child processes before removing it.

`--no-skip` disables schedule reduction for small reference searches. A failing order
prints a `--replay` argument. It records zero-based choices, including explicit `choose`
calls, or `start` for no choices. Replay one check against the same source and options.
A passing replay is a sample. A mismatch in choice counts or bounds fails the run.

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
| `claim law proof rest` | Proves an intermediate law, then uses it in the rest of the proof |
| `case x of ...` | One proof per case |

A theorem that uses itself on a smaller part of an argument is a proof by induction.
An `Int` that counts towards a bound also gets smaller:

```purescript
evensIsIdentity :: Int -> Theorem
evensIsIdentity n = theorem (evens n === n + 0) case n == 0 of
  true -> qed
  false -> by [ evensIsIdentity (n - 1) ]
```

- **Keep theorems in their own modules** (`Order.Proofs` for `Order`). Your app never
  imports them, so they stay out of the bundle.
- **To prove something about a local loop, copy the loop.** A theorem can't name the `go`
  inside `reverse`. Write the same loop in the proof module, show that `reverse` equals
  it with `qed`, and prove the rest about the copy. If they ever differ, that `qed` fails.
  See [Loops.Proofs](examples/src/Loops/Proofs.purs).
- **A law can be too weak.** An `append` that drops elements is still associative.

See [examples](examples/src), and [bogus](test/bogus/src/Bogus) for what gets rejected.

## Concurrent programs

Two programs that are each right can still get in each other's way. For those, write an
`EveryOrder`: a program in `Aff` that has to end with `true`.

```purescript
import Proof.Concurrent (EveryOrder, anyTime, everyOrder)

depositsAddUp :: EveryOrder
depositsAddUp = everyOrder do
  ref <- liftEffect (Ref.new 0)
  let
    store =
      { read: anyTime "reading" *> liftEffect (Ref.read ref)
      , write: \n -> anyTime ("writing " <> show n) *> liftEffect (Ref.write n ref)
      }
  parTraverse_ (deposit store) [ 1, 10 ]
  total <- liftEffect (Ref.read ref)
  pure (total == 11)
```

`purs-prove` runs it once for every order in which its steps can happen, and shows the
one that goes wrong:

```
FAILED  Accounts.Checks.depositsAddUp

src/Accounts/Checks.purs:11:1  Accounts.Checks.depositsAddUp
    false in this order:
      1. reading (number 1)
      2. reading (number 2)
      3. writing 1
      4. writing 10
```

It runs your compiled code on the real `Aff`, so forks, `parallel`, cancelling, `bracket`
and `AVar` do what they do in your app. Only timers, the clock and random numbers are
replaced.

| | |
|---|---|
| `anyTime name` | Something outside that takes an unknown time, such as a request |
| `choose name [ a, b ]` | Each of these is tried: answers, failures, inputs |
| `always name condition` | Has to be true after every step from here on |
| `untilQuiet` | Waits until nothing else can happen, to look at how things end up |

A check also fails if it gets stuck (a deadlock), if nothing catches an error, or if it
goes on forever. Timers never fire early but may fire late, so a short `delay` that starts
later can still lose to a long one. `Date.now()` and `performance.now()` return the earliest
feasible time consistent with timers that have already fired (and pin the current step to
that time), so elapsed time between `anyTime` steps without timers is `0`.

It covers every order, but only for the inputs and the number of fibers it has, so keep both
small and use `choose`. When two steps touch nothing of the same, such as two `Ref`s, it only
tries one order of the two, and those are the orders it counts. It stops at 100,000 and then
counts as failed, which `--orders` changes.

An order can fire up to 1,000 scheduled steps. Synchronous loops need the worker
timeout. `always` runs after registration and between steps. Keep observers synchronous
and prefer reads. Writes to watched cells force conservative scheduling. The main
result ends the order after the current step settles. The explorer also drains immediate
one-shot error timers from `Aff` up to the step cap. It does not wait for arbitrary
background work. Join fibers or use `untilQuiet` before returning when that work matters.

To see what steps touch, it watches `Ref`, `AVar`, `Aff` and `ST`. If a check loads other
JavaScript that could keep something, such as a database driver, it tries every order after
all and says so. That can be a thousand times as many, so keep what a check needs in modules
without such JavaScript.

If you ship what `purs-backend-es` makes, [run checks on that](#purs-backend-es).

See [Accounts.Checks](examples/src/Accounts/Checks.purs) and
[Suggestions.Checks](examples/src/Suggestions/Checks.purs).

## Networks and crashes

With `Proof.Network`, a check can have several processes, which ask each other things and
crash:

```purescript
paidOnce = everyOrder do
  { orders, charges, shop } <- newWorld
  server <- newProcess "server"
  _ <- forkAff do
    crash server
    start server "starting again" (shop.unpaid >>= traverse_ (finish shop))
  _ <- persistently 2 (request server "paying" (pay shop "a"))
  untilQuiet
  ...
```

| | |
|---|---|
| `request process task program` | Runs it in the process and waits for the answer. At any time it may fail because no answer comes, while the process goes on or only gets the request later |
| `requestUnreliably process task program` | Like `request`, except the network may drop or duplicate the request (0, 1, or 2 deliveries), to check idempotency |
| `start process task program` | Runs it in the process without waiting |
| `crash process` | At some point, all that goes on in the process stops, without cleaning up |
| `partition a b` | Splits the network between two processes so requests between them cannot be delivered or answered; returns an effect to heal it |
| `outside effect` | Runs an effect outside any process context, so background work outlives crashes |

What outlives a crash is what you keep outside, such as the `Ref` that stands for a disk. See
[Payments.Checks](examples/src/Payments/Checks.purs), where a shop that crashes between
charging and writing it down finishes that when it starts again.

## Databases

Most races of a web application are in its database. `Proof.Database` has transactions that
see each other, wait for each other and fail as those of Postgres do:

```purescript
newWorld = do
  db <- newDatabase
  orders <- table db "orders" _.id [ unique _.seat ] []
  let
    services =
      { transaction: \run -> transaction db ReadCommitted \tx -> run
          { orders: \{ seat } -> select tx orders \o -> o.seat == seat
          , reserve: insertIfNew tx orders
          , markPaid: \{ id } -> void (update tx orders (\o -> o.id == id) _ { paid = true })
          }
      , ...
      }
```

Use a transaction only inside its callback, with tables from the same database.
Initial rows must satisfy every primary and secondary unique key.

The rest is your own code. It has to get to its database through something like this
`services`, which is made from SQL in your application and from this in checks. The SQL itself
isn't checked. [Tickets](examples/src/Tickets.purs) sells each seat once and takes the money
once, whoever asks at the same time and wherever the server crashes.
[Bogus.Databases](test/bogus/src/Bogus/Databases.purs) has what goes wrong otherwise.

| | |
|---|---|
| `transaction db isolation run` | `ReadCommitted`, `RepeatableRead` or `Serializable`. If its process crashes, it is undone |
| `newDatabaseWith { connections }` | Limits how many concurrent transactions can run at once, to catch pool starvation deadlocks |
| `savepoint tx run` | Runs statements under a savepoint, rolling back only that part if it fails (`Either Error a`) |
| `select`, `selectForUpdate`, `selectForUpdateSkipLocked`, `selectForUpdateNoWait` | Row locking variants (`FOR UPDATE`, `SKIP LOCKED`, `NOWAIT`) |
| `update`, `delete` | Say how many rows there were |
| `insert`, `insertIfNew`, `upsert`, `upsertOn` | `ON CONFLICT DO NOTHING` and `ON CONFLICT DO UPDATE`. `upsertOn tx users "email"` is for a table with `uniqueNamed "email" _.email`, and can still fail if another transaction puts in the same key at that moment |
| `rows table` | What is committed, to look at in the end |

They fail with `duplicate key in <table>`, `could not serialize access`, `deadlock
detected` and `could not obtain lock on row in relation "<table>"`. As in Postgres, any of a
deadlock can be the one that fails, and `Serializable` may also fail transactions that would
have been fine. Of three in a tangle, Postgres now and then fails two where this fails one.
There are no foreign keys.

## Turso

With Turso, a write is best a batch: statements that are sent in one request, where all of it
happens or nothing. `Proof.Turso` has those, for its default engine, libSQL:

```purescript
db <- newDatabase
items <- table db [ check "in_stock" \i -> i.stock >= 0, unique "items.id" _.id ] [ { id: 1, stock: 1 } ]
orders <- table db [ references _.item items _.id, unique "orders.id" _.id ] []
let
  buy id = batch db ("orders for " <> id) ado
    _ <- insert orders { id, item: 1 }
    _ <- update items (\i -> i.id == 1) \i -> i { stock = i.stock - 1 }
    in unit
```

`buy "ann"` is `Right unit`, or `Left (Check "in_stock")` with nothing changed. Each statement sees
what those before it in the batch did. As they are sent together, no code can look at what came out
in between, so a `Batch` isn't a `Monad` and the decisions have to be in the statements.

Batches happen one after another and each is a single step, so there are few orders: for three
buyers of the last item, 6. See [Orders](examples/src/Orders.purs) and
[its checks](examples/src/Orders/Checks.purs), and [Bogus.Turso](test/bogus/src/Bogus/Turso.purs) for
what goes wrong otherwise.

| | |
|---|---|
| `insert`, `insertIfNew`, `upsert` | `ON CONFLICT DO NOTHING` and `ON CONFLICT DO UPDATE`. Still fail for a `CHECK` or a foreign key |
| `update`, `delete` | Like the ones before, say how many rows there were |
| `insertFrom`, `insertIfNewFrom`, `upsertFrom`, `updateFrom`, `deleteFrom` | With a subquery, such as `from orders`, for `INSERT ... SELECT` or `WHERE id IN (SELECT ...)` |
| `insertReturning`, `insertIfNewReturning`, `upsertReturning`, `updateReturning`, `deleteReturning` (and `*FromReturning`) | Return the inserted, updated or deleted rows |
| `onDeleteCascade`, `onDeleteSetNull`, `referencesOnDelete` | Foreign-key delete actions (`Restrict`, `Cascade`, `SetNull`) |
| `select` | Reads in a batch. Several of them see the same state |
| `mayLoseAnswers db` | The same database, where a batch may get no answer. It may have happened or not, or happen later, also when its process has crashed |
| `rows table` | What is committed, to look at in the end |

A constraint that doesn't hold is a `Left`, and only a missing answer is an error. The names are
those that libSQL gives:

- `Check` has the name of the constraint, or its SQL if it has none
- `Unique` has the table and its columns, such as `lines.order, lines.item`
- `ForeignKey` has none, as libSQL doesn't say which one it was

If several don't hold, the first statement counts. If a row breaks several unique ones, libSQL names
an `INTEGER PRIMARY KEY` or else the last in `CREATE TABLE`. So list them in that order, with the
`INTEGER PRIMARY KEY` at the end.

Some things to know:

- **Give the batch a mode in your application.** Without one, `batch` of `@tursodatabase/serverless`
  keeps what came before a statement that fails.
- **A `CHECK` lets `NULL` pass.** In SQL, `stock >= 0` is `NULL` if `stock` is, and that is fine for
  a `CHECK`. The function here gives a `Boolean`, so for a column that can be `NULL` it has to say
  `true` then. For the others there are `uniqueMaybe` and `referencesMaybe`.
- **Rows have an order here, but not in SQL.** Add `ORDER BY` to your SQL where it matters, and
  sort explicitly in `Query` (e.g. `Array.head <<< Array.sortWith ... <$> from t`) instead of
  relying on insertion order via `Array.head` / `Array.last`. For aggregates (`COUNT`, `SUM`) and
  `CASE WHEN`, use standard PureScript functions (`Array.length`, `Foldable.sum`, `if`/`case`)
  over `from t` and inside `update`. A check fails if an update depends on which row changes first,
  such as `SET nth = nth + 1` where `nth` is unique.
- **`insertIfNew` uses `ON CONFLICT DO NOTHING`.** It ignores uniqueness conflicts.
  SQLite's `INSERT OR IGNORE` also skips rows that violate `CHECK`. Foreign key
  violations still fail when foreign keys are enabled.
- **`Proof.Turso.Database` configures transport.** Tables own the data. Using another
  transport to send a batch still refers to those same tables.
- **Subqueries are read before the statement changes anything.** In SQL, one in `SET` that is about
  both the row and its own table sees the rows that have changed already.

There are no interactive transactions, and no foreign keys from a table to itself.

## Queues and key-value stores

With `prove-queue`, concurrent checks can also model at-least-once job queues (`Proof.Queue`)
and versioned key-value stores (`Proof.KV`):

| `Proof.Queue` | |
|---|---|
| `newQueue`, `newQueueWith { maxAttempts, visibilityTimeout }` | Creates a queue (`NoTimeout`, `AnyTime`, or `AfterMs`) |
| `enqueue`, `receive`, `tryReceive` | Enqueue and lease messages; crashing consumers or expired visibility timeouts redeliver automatically |
| `ack`, `nack` | Acknowledge or release a lease (stale leases are rejected); messages past `maxAttempts` move to `deadLetters` |
| `pending`, `inFlight`, `deadLetters` | Inspect queue state at the end of a check |

| `Proof.KV` | |
|---|---|
| `newStore`, `get`, `put`, `putWithTtl` | Versioned key-value entries with optional TTL expiry (`AnyTime` or `AfterMs`) |
| `putIfAbsent`, `compareAndSet`, `compareAndDelete` | Atomic conditional inserts, CAS/ETag updates, and deletes (plus `*WithTtl` variants) |
| `delete`, `snapshot`, `entries` | Remove keys or inspect final store contents |

A delivery lease belongs to the queue that issued it. Versions belong to their store.
Using either on another resource fails without changing either resource.

## State machines

A reducer can be right for each action and still get somewhere it shouldn't. An
`EveryState` tries every action in every state it can reach, for as long as there are new
ones, so it covers runs of any length:

```purescript
import Checkout (Status(..), update)
import Proof.Machine (EveryState, always, everyState, values)

checkout :: EveryState
checkout = everyState
  { start: [ { items: 0, status: Shopping } ]
  , actions: values
  , step: update
  }
  [ always "no empty orders" \cart -> cart.status /= Paid || cart.items > 0 ]
```

If that isn't so, it shows the shortest way there, and what each step changes:

```
FAILED  Checkout.Checks.checkout

src/Checkout/Checks.purs:8:1  Checkout.Checks.checkout
    "no empty orders" doesn't hold after these steps:
         { items: 0, status: Shopping }
      1. Pay
         status: Paying
      2. (Answered true)
         status: Paid
```

States need `Ord` and `Show`, and actions need `Show`. States that are equal count as one.
An action that isn't possible returns the state as it was.

| Rules | |
|---|---|
| `always name p` | True in every state |
| `eachStep name p` | True for every state, action and next state |
| `follows name design f` | Does nothing that a simpler machine doesn't allow. See below |
| `stopsOnlyWhen name p` | True wherever no action is possible, so it never gets stuck elsewhere |
| `canReach name p` | True in some state. Shows that the check gets to what it is about |
| `eventually name p` | Becomes true, whatever happens |
| `leadsTo name p q` | Whenever `p` is true, `q` is then or later |
| `againAndAgain name p` | Always becomes true again |
| `settles name p` | Stays true from some point on |

| Settings | |
|---|---|
| `fair actions` | One of these happens at some point, if from then on one is always possible |
| `stronglyFair actions` | The same if one is possible again and again |
| `onlyWhile p` | Doesn't go on from states where this is false |
| `canonical f` | Deduplicate states with the same key. The checker detects some rule disagreements |

- **`values` lists every action.** It takes the numbers from -3 to 3, the strings `""`,
  `"a"` and `"b"`, arrays of at most two elements, and `Generic` types with all their
  constructors, where a recursive type is in itself up to `depth` 2 times. `valuesFrom small { ints = [ 0, 100 ], depth = 1 }` takes others, and you can
  always write the list yourself. Your types need `Generic`.
- **Symmetry is a promise.** Equivalent states must agree on enabled transitions,
  successor classes, rules and fairness groups, including any renaming of actions.
  The checker cannot establish that promise for you. Safety witnesses keep concrete
  states. With symmetry, a liveness cycle describes transitions between classes.
- **Visual counterexamples and graphs.** `stateGraph`, `traceDiagram`, and `counterexample`
  render bounded reachable state graphs, safety traces, and liveness lassos as Mermaid
  diagrams. `counterexample` and `findTrace` give `Right Nothing` if nothing is wrong, and a
  `Left` if they reached their limit before they could tell. They omit `canReach`
  because no individual path shows unreachability. The exhaustive state budget
  includes initial states. A partly expanded state has unknown successors.
- **Nothing has to happen unless you say so.** Users leave and servers go down. So
  `eventually` fails until `fair` says what does go on by itself.
- **What is outside has to be in the state too**, such as requests that are under way.
  [Checkout.Checks](examples/src/Checkout/Checks.purs) puts a bank around the real `update`.
- **A design is a second, smaller machine.** `follows "a countdown" countdown jobsLeft` says
  that a job queue is a number that goes down one by one: `jobsLeft` turns each state into
  one of the design's, and each step has to be one the design can take, or leave its state
  as it is. This says what may happen, not that it does, so add an `eventually` for that.
- **It has to have an end of states.** It stops at a million and then counts as failed,
  which `--states` changes. For a machine that counts on forever, use `onlyWhile`.

See also [Jobs.Checks](examples/src/Jobs/Checks.purs).

## When there is too much to try

With `--samples 1000`, a check that has too many orders or states goes on with 1,000 random
runs, the same ones each time unless you change `--seed`. If nothing goes wrong, it is
`SAMPLED` and doesn't fail. This finds bugs that take many steps to get to, but says nothing
about what it hasn't tried.

## purs-backend-es

Checks run the JavaScript that `purs` makes. If you ship what
[`purs-backend-es`](https://github.com/aristanetworks/purescript-backend-optimizer) makes, have it
in your project and run them on that:

```sh
npx purs-prove --backend-es
```

It makes its own copy in `.purs-prove`, only of the modules that the checks need. If your build
passes `--int-tags` or `--directives FILE` to it, pass them here too, so that this is the same
JavaScript as yours. Theorems are proved about the code as it was before.

What a `Ref` does ends up where it is used, so it is watched there, and checks try the same orders
as without this. They try every order, and say so, if

- it isn't version 1.4.3, the one that this is tested with
- a check uses `toEffect` of `Control.Monad.ST.Global`, as nothing is left of that afterwards

## What works

- Data types, records, type classes, pattern matching, and recursion, also in local functions
- `Int`, `Number`, `Boolean`, `String`, `Char` and `Array` as they are in JavaScript.
  `n + 1 > n` is rejected because `Int` wraps, and `x == x` for a `Number` because of `NaN`
- Library code, checked from its own source, such as `Data.Map`, `State` and `Except`
- Most of `Data.Array`, `Data.List`, `Data.String`, `Data.Int` and `Data.Number`
- `Effect` and `Aff` programs with exceptions

The integer model preserves values outside the signed 32-bit range.
`(bottom :: Int) / (-1)` is 2147483648, and `0 / (-5)` is negative zero. Both can
pass through functions, records and `Int.toNumber`. `Int.fromNumber` also preserves
negative zero. `==` and literal patterns treat both zeros alike. A proof using `===`
distinguishes them because their reciprocals differ after conversion to `Number`.
Adding zero explicitly coerces a value to a signed 32-bit word. This is why the
induction example compares `evens n` with `n + 0`.

Arrays keep JavaScript lengths through 4,294,967,295 and indices through 4,294,967,294.
`Array.length`, `findIndex`, `findLastIndex` and `mapWithIndex` preserve those values.
`Array.last`, `init` and `unsnoc` compute `length - 1` using signed arithmetic. Above
2,147,483,648 elements, `last` and `unsnoc` return `Nothing`, and `init` interprets
the negative slice endpoint relative to the end. As with other pure operations,
proofs describe returned values. They do not guarantee that a requested allocation
will succeed or that a result beyond JavaScript's maximum array length can be created.

Nothing is known about other functions written in JavaScript, except that they return the same
result for the same arguments. The checker lists the ones it took that on trust for. They
include `toUpper`, `Int.fromString`, `Int.pow`, regular expressions, and `show` on a `Number`.

A function whose recursive call is the last thing it does is accepted even if nobody knows
that it ends. Proofs about it then mean "if this finishes, the result is right", and the
checker lists it too.

About an `Effect` or an `Aff`, you can prove which effects run, in what order, and what
happens to exceptions, but not what the effects do. `retry 3 (pure a) === pure a` can be
proved, but not that a `Ref` holds what was written to it. A theorem sees one fiber.
Forks, `parallel` and cancelling are for checks.

## What doesn't

A theorem that reaches one of these fails and says why:

- Recursion that can't be seen to end, unless the recursive call comes last
- Types that contain functions from themselves, such as `newtype F = F (F -> Int)`
- `unsafeCoerce`, and other foreign functions that promise a value of any type
- `ST`, and functions with a `Partial` constraint, except in the library functions above

## What you trust

- The translation, in [cli/src/PursProve](cli/src/PursProve), and what
  [Models.lean](cli/lean/Models.lean) says about library functions, which the tests compare with
  the JavaScript on random inputs
- For checks, that [explore](cli/explore) tries every order that makes a difference, and
  [Proof.Machine](packages/prove-machine/src/Proof/Machine) every state. The tests compare it with simulated event loops, and with simpler searches on
  random programs and machines
- That `Proof.Database` does what your database does. The tests run random transactions in
  every order in it and in a real Postgres
- That `Proof.Turso` does what Turso does. The tests run random batches in every order in it and in
  `sqld`, the server of libSQL, and also all at once. Your SQL itself isn't checked
- That foreign functions have the type they claim, and are pure unless they are effects.
  An `Error` that isn't a JavaScript error breaks this
- The PureScript compiler, and Lean's checker. With `--backend-es`, checks run what
  `purs-backend-es` made, mistakes included. For theorems you trust it, and without that option for
  checks too
- That we know all that `purs-backend-es` 1.4.3 puts elsewhere and that can change: `Ref` and `ST`.
  The tests run the same checks and random programs on what both compilers make
- That the program has enough stack and memory

## Development

| | |
|---|---|
| [packages](packages) | What you import, each with its own `spago.yaml` |
| [cli](cli) | The checker: `src` translates to Lean, `lean` has the models, `explore` runs concurrent programs in every order |
| [examples](examples) | What has to pass |
| [test](test) | Tests and fixtures with [expected verdicts](test/expected.txt), including deliberately false laws and positive controls |

```sh
npm test
npm run prove
npm run format
npm run format:check
npm run test:consumer
npm run benchmark
```

`Test.Database` needs `initdb` and `postgres` on `PATH` (on Debian/Ubuntu these are in
`/usr/lib/postgresql/<version>/bin`), and `Test.Turso` needs `sqld` (the libSQL server).
Both tests are skipped without them, and start a server of their own in a temporary folder
when present.

Automatic CI is temporarily paused for pushes and pull requests. You can run
the [CI workflow](.github/workflows/ci.yml) manually from GitHub Actions.
It requires both database comparisons and runs on Node 22.15.0 and 26.

The [model manifest](cli/lean/manifest.json) records the Lean toolchain, modeled
declarations, package versions, source and FFI hashes and directly compared functions.
The CLI rejects changed implementations in proof dependencies. After reviewing changes
to [models](cli/lean/Models.lean), [arithmetic proofs](cli/lean/Arithmetic.lean),
[tactics](cli/lean/Tactics.lean) or dependency sources, run `node test/manifest.js --write`
and review the diff. [Boundary tests](test/array-bounds.lean) check maximum array
lengths and indices symbolically. The [JavaScript comparisons](test/models.js)
use sparse arrays to exercise the same boundaries without allocating billions of elements.
The installed consumer test packs the CLI and uses a temporary workspace with local
library sources. Benchmarks report measurements without enforcing wall-clock thresholds.

To get `sqld`:

- Prebuilt binaries are published in the `libsql-server-*` releases of
  [`tursodatabase/libsql`](https://github.com/tursodatabase/libsql/releases) (or via its
  `libsql-server-installer.sh` script).
- With Homebrew: `brew install libsql/sqld/sqld` (installing the Turso CLI via
  `brew install tursodatabase/tap/turso` also installs `sqld` as a dependency).
- From source with Cargo: `cargo install --git https://github.com/tursodatabase/libsql.git sqld`.
