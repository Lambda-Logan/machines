# mvc and our effects framework

What Gabriella Gonzalez's `mvc` (and `pipes`, `pipes-concurrency`, `managed`, `foldl` under it) does, what it can teach this module, and where it cannot.

**Provenance.** Written against the prototype this module grew from (`effects-proto`, with the bins in a crate `sin-bin`): `src/lib.rs` there is `src/nonblocking/experimental/mod.rs` here, `loop-proto/src/lib.rs` is `sin_bin.rs`, `plan-macro/src/lib.rs` is `plan/src/lib.rs`, and the tests and examples carry an `experimental_` prefix. Line numbers are to that tree. Of section 4, P1 (one loop with a tape) and P4 (barriers per resource) are built here, as is the fix of probe 3 (a machine's requests carry their kinds) and an `each!` with a fold in place of P5; P2, P3 and P6 to P8 are not.

**Sources read.** Cloned from github.com/Gabriella439 (shallow, Nov 2026): `Haskell-MVC-Library` (HEAD 51c6805, Sep 2022; `src/MVC.hs` 503 lines, `src/MVC/Prelude.hs` 227, `README.md`), `Haskell-Pipes-Library` (`Pipes/Internal.hs`, `Pipes/Core.hs`), `pipes-concurrency` (`Pipes/Concurrent.hs`), `managed` (`Control/Monad/Managed.hs`), `Haskell-Foldl-Library` (`Control/Foldl.hs`). (The repo names `Haskell-Pipes-Concurrency-Library` and `Haskell-Managed-Library` no longer resolve; the current names are `pipes-concurrency` and `managed`.) Blog posts fetched with WebFetch: [mvc announcement][mvc-post], [scalable program architectures][scalable], [the category design pattern][catpat], [why free monads matter][free], [cooperative threads in 33 lines][threads] (only the first half came through; the scheduler section was not in the fetched text, so I cite nothing from it). File paths below are relative to those repos (`MVC.hs` = `Haskell-MVC-Library/src/MVC.hs`, etc.). Our code is cited at its paths under `/home/claude/effects-proto` (lines as of the original, unmodified tree).

**What I ran.** `cargo test -q --release --offline` in `effects-proto` (all pass: 49 tests incl. 7 doctests). A copy at `/tmp/effects-proto-mvc` with three changes (section 6): a `scoped` bin, `Recorded` folded into `Effects` as a tape parameter, and four probe tests in `tests/mvc.rs`. The originals under `/home/claude` are untouched.

---

## 0. Findings in one page

1. **mvc is open-loop; we are closed-loop. That one difference generates nearly everything.** mvc's inputs never depend on its outputs: Controllers push, the Model maps, Views consume synchronously in the model's thread (`MVC.hs:393-400`). So it needs no correlation, has nothing in flight on the output side, needs no drain or cancel, and its replay is sound for free. Ours feeds answers back to the requests that caused them, with many in flight. Correlation, `Ordered`/`Keyed`, kinds, cancellation, `Recorded`/`replay` with divergence checks: all of it is the cost of closing the loop. mvc has none of it and needs none of it.
2. **A bin is exactly mvc's `Managed (View Req, Controller Got)`.** mvc says the View and Controller of the sdl example "must be Managed together" because they share setup (`Prelude.hs:145-147`). A `SinBin` is that pair (`start` = the View, `next` = the Controller), plus correlation and a termination rule that mvc's pair lacks. This settles the terminology from mvc's side: bins, tuners and in-flight tables are View/Controller/Managed (the edge). Machines, plans and `Wiring` structs are the Model.
3. **What mvc has that we lack is closure at the edges, plus a single runner.** Views, Controllers and `Managed` are Monoids, and `runMVC` is the only consumer (`MVC.hs:152-159, 348-363`). Our bins do not combine. Observers (the log) do not combine. And there are five or six loop bodies (`drive`, `replay`, `direct`'s pump, `map_async`, plus sin-bin's `drive`/`Replay`).
4. **The mvc ideas that pay off cheaply.** (a) One loop with a tape parameter. I prototyped it: `Recorded` becomes `Effects<B, Req, Got, &mut Log>`, the refusal diagnostic is preserved, and the full suite passes. (b) A `Managed`-style scoped bin. Prototyped: it borrows its world, and no thread outlives the run. In the same test, `threads` returned with a cancelled query's thread still running. (c) `direct` reusing the loop's in-flight table instead of a hand-synced copy.
5. **The mvc idea that pays off most is not a type but a fact.** mvc's `Controller` `<>` interleaves independent sources, and each source keeps its own order. In our lattice that is `Per<AnyOrder, ConsistentOrder>` (our `KeyOrder`). Our kinds have no place for "commutes with everything except itself". A probe shows the consequence: an outside source written as a protocol line must be a `command`, and while it is pending it holds back every other request of its plan, queries included (10 ms of pricing waited 1000 ms for the user to type). Proposal: per-resource barriers (`command(stdin)`, `command(db)`). This also makes products of sub-plans sound, which an `each!` over `call!`s needs.
6. **Refuted:** pipes' `Proxy` as the runtime type of our loop (it has one request outstanding, in lockstep). `Model` as a Pipe in place of `BlackboxMachine` (`plan!` already plays that role). `Managed` as a general resource monad (Rust has RAII). A foldl Applicative over sub-plans (foldl's product is of consumers of one stream, which affine-cat already has as `Pair`; a product of sub-plans is a product of processes).
7. **Side findings from the probes, not from mvc.** `Raced`/`Ordered` machines yield `Vec<(Seq, Req)>`, whose `Beat` marks every request a command (`src/lib.rs:269-274`). So the protocol's `query` is ignored for them: an unwanted query is drained, not cancelled (witnessed: 300 ms). Kind semantics live in four places (`Cx`, `Flights`, `Cached`, `Beat`). `Wiring` routes by answer variant, so two ports cannot share a request type.

---

## 1. mvc's architecture, from the source

### 1.1 The four types

| Type | Definition | Read as |
|---|---|---|
| `Controller a` | `newtype Controller a = AsInput (Input a)` (`MVC.hs:152`); `Input a = Input { recv :: STM (Maybe a) }` (`Concurrent.hs:63-64`) | an exhaustible concurrent source; `Nothing` = sealed and drained |
| `View a` | `newtype View a = AsFold (FoldM IO a ())` (`MVC.hs:260`) | an effectful fold over outputs (begin, step, done) |
| `Model s a b` | `newtype ModelM m s a b = AsPipe (Pipe a b (StateT s m) ())`; `type Model = ModelM Identity` (`MVC.hs:330-331`) | a pure stateful stream transformer; `Identity` base means no IO by type |
| `Managed a` | `newtype Managed a = Managed { (>>-) :: forall r . (a -> IO r) -> IO r }` (`Managed.hs:136`) | a bracketed resource in CPS, composable as a Monad |

The README claims "Only four types, and 8 primitive functions" (`README.md:47`). The export list has ten (`asInput, keeps, asSink, asFold, handles, asPipe, runMVC, generalizeMVC, managed, loop`, `MVC.hs:65-106`). I read `generalizeMVC` and `loop` as later additions.

The newtype over `Input` exists "to restrict the API to ensure that `runMVC` is the only way to consume" Controllers (`MVC.hs:156-159`).

### 1.2 `runMVC`

`runMVC :: s -> Model s a b -> Managed (View b, Controller a) -> IO s` (`MVC.hs:369-377`) is `generalizeMVC generalize`. Its body (`MVC.hs:393-400`) is three lines:

- `with viewController` acquires the edge.
- The View's `FoldM` is lifted into `StateT`.
- `impurely foldM fold' (fromInput input >-> hoist (hoist cb) pipe)` is run under `execStateT initialState`.

So: one thread reads the merged input one item at a time (`fromInput`, `Concurrent.hs:190-200`), runs the pure pipe, and runs each View step inline for each output. The run ends when the input is exhausted (every source sealed and drained) or the pipe returns. It returns the final state. When it returns, `with` releases everything the `Managed` acquired. `forkManaged` uses `withAsync` (`Prelude.hs:42-48`), which, by my knowledge of `async`, cancels the producer threads at that point.

Only one View and one Controller are accepted. This "enforces a single entry point and exit point" (`MVC.hs:356-362`); several are unified by their Monoids first.

### 1.3 `Managed`

`Managed` turns nested `withXXX` callbacks into a Monad (`Managed.hs:4-59`, instances `138-172`). `instance Monoid a => Monoid (Managed a)` lifts any Monoid through acquisition (`Managed.hs:168-172`). That is how `Managed (View b, Controller a)` values combine: the pair's Monoid is `(View <>, Controller <>)`.

The docs are candid about two hazards:
- `with` lets a resource escape its scope (`Managed.hs:281-303`).
- `Managed` leaks space in an infinite loop (`Managed.hs:78-93`).

`runManaged` is "enforcing that no acquired resources leak" (`Managed.hs:308-310`).

### 1.4 How concurrency is distilled into one pure thread

- **Every Controller is a producer thread pushing into an STM mailbox.** `producer buffer prod = forkManaged $ do (o, i, seal) <- spawn' buffer; ...` (`Prelude.hs:54-57`). The `Buffer` decides capacity and loss: `bounded n`, `unbounded`, `latest a` (keep one), `newest n` (drop oldest) (`Concurrent.hs:320-356`).
- **`c1 <> c2` is `Input`'s `<|>`.** That is STM `<|>` over the two `recv`s, falling back to the other when one is exhausted (`Concurrent.hs:81-97`). I read STM's `<|>` as `orElse`, which is **left-biased**: when both have values, `c1` wins, so a busy `c1` can starve `c2`. mvc's docs only say combining "interleaves their values" (`MVC.hs:143`). No fairness is promised.
- **The model thread sees one sequential stream.** All nondeterminism is in which item the merge picks next and when.
- **Views run synchronously in the model thread.** A slow View stalls the Model. There are never outputs "in flight".
- **Sources end by sealing.** A mailbox is sealed explicitly (`spawn'`'s third component) or when either end is garbage-collected (`Concurrent.hs:221-222, 265-272`).

### 1.5 What replay, testing and equational reasoning it actually enables

- **Testing.** The Model is a `Pipe` over `StateT s Identity`, so tests feed lists. `Pipes.toList (each [...] >-> pipe)` and a QuickCheck property are the shipped examples (`Prelude.hs:212-223`). "The more logic you move into the pure core the more you can exercise your program purely" (`Prelude.hs:212-213`, paraphrased).
- **Replay.** The announcement claims you can "record and replay bugs reproducibly" ([mvc-post]). The library ships no recorder. Replay means re-feeding a recorded input stream to the same pure Model. That is sound only because inputs never depend on outputs: there is nothing to check for divergence. Recording the merged stream is the user's job; my judgement is that it would be done as a producer that tees `fromInput`.
- **Equational reasoning.** "You can formally prove properties about your model using equational reasoning because the model is IO-free and concurrency-free" (paraphrase of `Prelude.hs:225-226`). Determinism is relative to the input stream. Nothing states which interleavings the Model tolerates.
- **Typed purity.** `Model = ModelM Identity` (`MVC.hs:331`). The base monad forbids IO in the model, and the types forbid mixing View/Controller logic into it (`MVC.hs:352-354`).

### 1.6 Laws, and what is closed under composition

| Thing | Structure (cited) | Laws stated | Closed? |
|---|---|---|---|
| `Controller a` | Functor, Monoid (`MVC.hs:162-173`) | `fmap f (c1 <> c2) = fmap f c1 <> fmap f c2`, `fmap f mempty = mempty` (`148-150`) | yes: `<>` of Controllers is a Controller |
| `keeps` | prism/traversal filter on Controllers (`196-212`) | `keeps (p1 . p2) = keeps p2 . keeps p1`, distributes over `<>` (`188-194`) | yes |
| `View a` | Monoid (via `FoldM` Applicative: run both, left then right, `Foldl.hs:415-424, 436-445`), Contravariant (`MVC.hs:262-270`) | contramap distributes (`256-258`) | yes |
| `handles` | prism/traversal dispatch on Views (`304-310`) | `handles (p1 . p2) = handles p1 . handles p2`, distributes over `<>` (`296-302`) | yes |
| `Model s` | Category via pipes' `<-<` and `cat` (`333-336`) | `asPipe` is a functor from the Pipe category (`338-346`) | yes, sequentially; no parallel composition of Models |
| `ListT (State s)` models | Monad and Monoid | "Independent computations" (case on a sum, `420-430`), "Overlapping inputs" (`<>` fan-out, `447-461`), "End-to-end" (`>=>`, `466-472`) | yes; mvc recommends staying in ListT as long as possible (`412-415`) |
| `Managed` | Monad, `Monoid a => Monoid (Managed a)` | Monad laws (implicit) | yes |

The stated principle: architectures from category theory "reduce complexity and prevent proliferation of concepts" (`README.md:7-10`). The [scalable] post's form of it: combining components should yield a component of the same type, or you build an "unmanageable tower of abstractions". Its [catpat] precursor says lawful composition is "free from edge cases".

Two caveats. These laws are stated in haddocks: the mvc repo has no test suite (its file list is `src/MVC.hs`, `src/MVC/Prelude.hs` and build files). And the announcement admits a limit: "I did not design the library to handle changing numbers of inputs and outputs" ([mvc-post]).

### 1.7 The foundations, as far as they bear on us

- **pipes `Proxy`** is a free monad over two interfaces: `Request a' (a -> Proxy ...) | Respond b (b' -> Proxy ...) | M (m (Proxy ...)) | Pure r` (`Internal.hs:72-76`). A `Client a' a` sends `a'` and waits for one `a` (`Core.hs:413-414, 749`). There is exactly one continuation, so **exactly one request is outstanding**. Composition is lockstep rendezvous: `+>>` "pairs each request in p with a respond in f" (`Core.hs:667-684`). `>\\` "replaces each request in p with f" (`Core.hs:436-455`), which is handler substitution. Five categories (respond, request, push, pull, Kleisli; `Core.hs:182-199`) and `reflect` duality (`Core.hs:686-727`). Proxy's own Applicative is sequential (`Internal.hs:86-99`), not concurrent.
- **pipes-concurrency.** `Output a = a -> STM Bool`. Its Monoid broadcasts to both (`Concurrent.hs:107-114`). Its `Decidable` instance's `choose :: (a -> Either b c) -> Output b -> Output c -> Output a` routes a sum to two sinks (`Concurrent.hs:130-134`). `withBuffer` exists "to prevent deadlocks" (`Concurrent.hs:304-317`).
- **foldl.** `data Fold a b = forall x. Fold (x -> a -> x) x (x -> b)` (`Foldl.hs:237-238`). Its Applicative runs two folds over **the same input in one pass** (`275-284`), and the Monoid lifts through it (`306-311`). `FoldM m` is the same with effects (`405-445`), and is what a View is.
- **Free monads.** The free-monad post's thesis is separating a program-as-data from its interpreters: "We benefit from decoupling the interpreter and the syntax tree" ([free]). The threads post builds threads as `FreeT ThreadF` with `Fork | Yield | Done` ([threads]).

---

## 2. Mapping: mvc/pipes concept to our nearest piece

Marks: **exact** = same structure; **analogy** = same role, different structure; **none** = no counterpart.

| mvc / pipes | Ours (path:line) | Mark | Where the square fails to commute |
|---|---|---|---|
| `Model s a b` (pure, stateful) | a machine: `BlackboxMachine<(Seq, Got)>` yielding requests; plan `State` + `Cx` | analogy | ours is a Mealy step per input (`repo/src/src/machines.rs:856-882`), a Pipe can await many times per yield. Both are pure by intent, but only mvc's by type |
| `Model`'s state `s` (`StateT`) | `&mut self` of a machine; a plan's generated `State` ("state is data", `plan-macro/src/lib.rs:1, 22-25`) | exact | none: both are the app state |
| `Pipe`/`ListT` authoring, "convert to Model late" (`MVC.hs:322-324, 412-415`) | `plan!` (straight-line code compiled to a state machine), converted to a machine late by `Plans::start` (`src/lib.rs:1840`) | analogy | ours compiles to data (Clone, Debug, `dot` graph); pipes' continuations are closures |
| `Controller a` | `SinBin::next` (`loop-proto/src/lib.rs:44-52`) | analogy | ours is pull-blocking and returns `None` when **nothing is outstanding**; mvc's ends when **sources are sealed**. Our arrivals are caused by requests, mvc's are not |
| `View b` | `SinBin::start` | analogy | a View completes its effect before the next input; `start` returns with the effect in flight |
| `Managed (View b, Controller a)` | a bin: `SinBin<(Seq, Req), (Seq, Got)>`; `Inline`, `Threads`, `Sim` (`src/lib.rs:465-476, 893-955`) | analogy (strong) | same role and shared setup (`Prelude.hs:145-147`); ours adds correlation by `Seq` and a request-driven end |
| `Managed` (bracketing) | Rust ownership/Drop; nothing scoped for threads (`threads` needs `W: 'static`, `src/lib.rs:469-476`) | none | see P2 |
| `runMVC` | `Effects::pump_into` (`src/lib.rs:428-454`), `ended(..)` | analogy | ours also drains world-changing requests and cancels queries at the end (`src/lib.rs:381-390`); mvc has nothing in flight to drain |
| `data TotalInput = InA A \| ...` + `fmap InA` | the `Got` enum from `protocol!` (`src/lib.rs:486-521`) | exact | ours is generated, one line per effect |
| `handles _OutD viewD <> ...` (disjoint prisms) | the `World` trait, one method per line; `Request::answered_by` is the generated total match (`src/lib.rs:514-519`) | exact for disjoint prisms | mvc's `<>` also allows overlapping handlers (both run); ours is one method per variant |
| `keeps prism` | `Asked::from_got` (`src/lib.rs:501-508, 1290-1297`) | analogy | `keeps` drops non-matching values; `from_got` is partial-by-construction (`unreachable!`), safe because the slot's type fixes the variant |
| ListT "Independent computations" (`MVC.hs:420-430`) | `Wiring::route`: one total match from answer to port (`src/lib.rs:814-823`, `examples/app.rs:120-125`) | exact | mvc's result is again a model of the same type; ours is a `Wired<W>`, which is also an `Asker` and could be a port. Closure holds in type, but see §3 (routing by variant) |
| ListT "Overlapping inputs" (fan-out with `<>`) | none for answers (each answer goes to its asker); the tape sees every arrival | none / analogy | correlated answers are not broadcasts |
| `Controller <>` (interleave sources) | `Threads`: one mpsc channel fed by one thread per request (`loop-proto/src/lib.rs:54-82`) | analogy | ours merges replies within one bin; no `<>` between bins |
| `Controller <>`'s order contract | `KeyOrder = Per<AnyOrder, ConsistentOrder>` (`src/lib.rs:987`) | exact (my reading) | mvc never states it; for `latest`/`newest` buffers it also drops, which our lattice would have to say |
| `Buffer` (`bounded`, `latest`, `newest`, ...) | `Ordered`'s window (`src/lib.rs:104-142`), `Capped` (`535-591`) | analogy | we have no lossy buffer; we never drop a non-query |
| sealing, `withAsync` cancel on exit | `SinBin::cancel`, orphans, `Cx::forsake`, `Flights::finish` (`src/lib.rs:365-390, 1530-1556`) | analogy | ours is per request and per kind; mvc's is all-or-nothing at scope exit |
| `Proxy`'s `Request a' (a -> ...)` | `ask!` / `spawn!`+`wait!` in a plan | exact for one ask at a time | `spawn!` puts many requests in flight; a Proxy cannot |
| `handler >\\ client`, then `runEffect` | `direct` (each wait pumps the bin, `src/lib.rs:1673-1712`) with an `Inline` world | analogy | `direct` still numbers, cancels and drains |
| request category `\>\` (handlers that themselves request) | none: a `World` method is an impure function, not a plan | none | see P7 |
| push/pull categories | `Faucet`/`Sink` (push) in affine-cat; `map_async` (pull, `src/lib.rs:848-885`) | analogy | no feedback in pipes' push/pull composition |
| `reflect` | none | none | |
| `Fold` / `FoldM` | `Machine` (`first_step/next_step/end`) and `BlackboxMachine` (`step/end`) | exact in shape | ours carries a contract; foldl's does not |
| `Fold` Applicative / Functor | affine-cat `Pair` (`machines.rs:2297`), `map_footnote` (docs cite foldl, `machines.rs:1176-1188`) | exact | `Pair` also computes the contract meet |
| replay = re-feed the input list | `Recorded` + `replay` (`src/lib.rs:1052-1119`) | analogy | ours must check the requests (`Asked` events) because inputs depend on outputs |
| QuickCheck over inputs | seeded schedules: `Pick::Seeded`, `Sim` seeds (`tests/plans.rs:30-41`, `tests/effects.rs:146-154`) | analogy | we sweep the interleaving, which mvc does not own |
| `generalizeMVC` (monad morphism) | none | none | |
| (no counterpart in mvc) | kinds, `Cached`, `Keyed`, `Racing`/`first!`, contracts, `Stalled`, `dot` | — | see §3 |

---

## 3. What each has that the other lacks

### mvc has, we lack

- **Closure at the edges.** Views, Controllers and `Managed` combine with `<>` into the same types (§1.6). Our bins do not combine: `Capped<B>` and `Cached<B>` wrap one bin, and nothing takes two. Our observer of a run (the `Log`) is a fixed choice between two types (`Effects`, `Recorded`).
- **One runner.** `runMVC` is the only consumer (`MVC.hs:156-159, 352-354`). We have `drive` (`src/lib.rs:393-426`), `replay`'s walk (`1085-1119`), `direct`'s pump (`1683-1706`, which re-implements numbering, cancel and drain: "It numbers, starts, cancels and drains as Effects over Plans does", `1675-1677`), `map_async` (`867-885`), and in `sin-bin` another `drive` and `Replay` (`loop-proto/src/lib.rs:187-221, 279-310`).
- **Purity by type.** `Model = ModelM Identity`. Rust has no effect typing: a `BlackboxMachine::step` can print, sleep, or share an `Rc<Cell>` with the bin. `ztd-lint` polices loops, not purity (`repo/src/ztd-lint/src/lib.rs:84`, its marker `allow(loop):`).
- **Unsolicited inputs as a first-class thing.** A Controller produces with no request (stdin, ticks, clicks). Our arrivals are answers. The only uncaused inputs are a machine's `first` items at start (`src/lib.rs:121`). Outside sources have to be written as protocol lines; probe 2 (§6) shows what that costs.
- **Small surface.** 4 types and about 10 functions, against ~50 public items in `src/lib.rs` (55 `pub` items counted, 5 of them `#[doc(hidden)]`), 2 exported `macro_rules`, `plan!`, and six in-plan macros.

### We have, mvc lacks

- **Feedback with correlation.** `Seq` per request, `Slot`/`Handle<R>` with the answer's type following from the question (`src/lib.rs:1259-1297`). mvc's model cannot ask. To get answers you wire a mailbox from a View to a Controller by hand and correlate yourself.
- **Many requests in flight.** `spawn!`, `each!` and independent `ask!`s start together (`plan-macro/src/lib.rs:886-889`). `Ordered` reorders, `Keyed` reorders per key. Even pipes' `Proxy` has one request outstanding (`Internal.hs:73`).
- **Kinds.** `query`/`commute`/`command` decide what runs side by side, what is cached, and what is cancelled (`src/lib.rs:230-249`). mvc has no notion of an effect's algebra.
- **Cancellation with meaning.** Orphaned queries are cancelled; world-changing requests are drained (`src/lib.rs:365-390`). `first!` losers are forsaken by the move checker (`1324-1388`). mvc cancels everything at scope exit and has no in-flight outputs to worry about.
- **Contracts on order and repeats.** Logic that needs order is refused under raced arrivals at compile time (`src/lib.rs:38-55`). Racing logic is refused unless recorded (`1158-1187`). mvc's Model receives an interleaving with no statement of what it tolerates.
- **Checked replay.** `replay` reports the first event at which the logic diverged (`src/lib.rs:1082-1119`). mvc ships no recorder.
- **Plans as data.** Suspended plans can be copied and resumed (`tests/checkout.rs:194-236`), report where they stalled (`Stalled`, `1787-1794`), and expose their graph before running (`StepInfo`, `dot`).
- **Simulated time** (`Sim`, `src/lib.rs:887-955`).

### Where mvc is worse than us, candidly

- Its `<>` on Controllers is left-biased (my reading of STM `orElse`) with no fairness statement.
- Views are synchronous, so a slow output stalls the model.
- Sealing can ride on garbage collection, so ends are nondeterministic.
- It handles a fixed number of inputs and outputs, by the author's admission.
- Its laws are stated in comments, not tested in the repo.
- "Replay" is a slogan without a recorder.

### Where we are worse than mvc, candidly

- Concept count, and the six loops above.
- Edges that do not compose.
- Kind semantics spread over four places: `Cx::release` (barrier, `src/lib.rs:1501-1515`), `Flights` (cancel and drain, `365-390`), `Cached` (epochs, `593-719`), and `Beat` (which decides what kind the loop sees, `264-274`). The `Vec` impl of `Beat` ignores the protocol's kinds, so machines run with `Raced`/`Ordered` never get query cancellation (probe 3).
- `Wiring` routes by answer variant: `route(seq, got)` gets the port's own `seq`, and ports number from 0 independently (`src/lib.rs:338-339`). So two ports cannot ask the same request type. `Wiring` is closed in type (a `Wired` is an `Asker`) but not under "two copies of a machine"; that needs `Plans`/`Keyed`, which correlate by owner (`1836`).
- `threads` leaks the threads of cancelled queries past the end of the run (probe 1).
- "Blind" means "a function of the answers, not of their arrival order". It does not mean "the same result every run": `tests/kinds.rs:111-123` sorts per-instance results because shared commands interleave by schedule. That is consistent, and the same deal mvc makes (determinism relative to inputs), but our docs could say it as plainly.

---

## 4. Improvements, ranked by payoff per effort

| # | Proposal | From mvc | Removes / unifies | Effort | Payoff | Status |
|---|---|---|---|---|---|---|
| P1 | One loop, tape parameter; tapes as a Monoid of observers | single `runMVC`; View Monoid | `Recorded` as a type and its duplicate `Faucet` impl; makes room for metrics/trace taps without new loops | low | medium | **run** (prototype) |
| P2 | `scoped` bin (`Managed` in `std::thread::scope`) | `Managed`, `runManaged`'s no-leak rule | `'static` on worlds; leaked threads | low | medium | **run** |
| P3 | `direct` shares the loop's in-flight table | single runner | a hand-synced copy of numbering, cancel and drain | low | medium | argued |
| P4 | Per-resource kinds (`command(stdin)`, `query(db)`) | Controller `<>` = independent sources commute, each in its own order | the need for a Controller concept; enables sound sub-plan products (P5, P7) | medium | high | argued, gap **run** |
| P5 | `each!` with an early-exit fold, admitted by contract | foldl `Fold` + our lattice | `first!` over `Vec` (forces `Recorded`) for any/all/quorum searches | medium | high | argued |
| P6 | Replay as a bin | replay = re-feed the same runner | `replay`'s own loop | medium | medium | argued |
| P7 | Layers: a protocol line answered by a plan over a lower protocol | pipes' request category `>\\` | per-site `call!(tries::<..>)` wrappers | high | medium-high | argued |
| P8 | Bin Monoid via executors sharing one mailbox | `Controller <>`, `Decidable Output` | custom bins for mixed execution | high | low now | argued |

### P1. One loop, parameterised by a tape (run)

**Source.** `runMVC` is the only consumer (`MVC.hs:352-354`). Recording is not the Model's business: in mvc it would be an edge tee. Views combine by `<>` (`MVC.hs:262-267`).

**Our duplication.** `Effects` and `Recorded` already share `drive` and a private `Tape` trait (`src/lib.rs:321-336, 393-426`). They differ only in the tape and in which logic they admit.

**Change (prototyped in `/tmp/effects-proto-mvc/src/lib.rs`):**

```rust,ignore
pub struct Effects<B, Req, Got, T = ()>(B, Vec<(Seq, Req, Kind)>, Vec<Seq>, T, PhantomData<fn() -> Got>);
pub type Recorded<'l, B, Req, Got> = Effects<B, Req, Got, &'l mut Log<Req, Got>>;
impl<B: SinBin<(Seq, Req), (Seq, Got)>, Req, Got> Effects<B, Req, Got> {
    pub fn new(bin: B, asks: impl OrderBlind<Req>) -> Self;
    pub fn recorded<'l>(bin: B, asks: impl Beat<Req>, log: &'l mut Log<Req, Got>, why: &'static str)
        -> Recorded<'l, B, Req, Got>;
}
#[diagnostic::on_unimplemented(message = "this logic depends on which answer came first, ...")]
pub trait Admits<Req, H> {}
impl<Req, H: OrderBlind<Req>> Admits<Req, H> for () {}
impl<Req, Got, H: Beat<Req>> Admits<Req, H> for &mut Log<Req, Got> {}
impl<Req: Clone, Got, H: Beat<Req>, B: SinBin<..>, T: Tape<Req, Got> + Admits<Req, H>> Faucet<H> for Effects<B, Req, Got, T> { .. }
```

Result: 113 changed lines in `lib.rs` and 4 call sites (`Recorded::new` becomes `Effects::recorded`). The full suite passes, including the compile-fail doctests. Racing logic under `Effects::new` still gets the custom message (§6).

**Next step (argued).** Make `Tape` public, with `impl<A: Tape, B: Tape> Tape for (A, B)` and `Admits` for a pair if either side admits. Metrics, tracing and logging then become tapes (mvc's View Monoid), with no new loop.

**Removes.** One public type. It does not remove `Blind`/`Races`/`OrderBlind`: those carry what `plan!` infers about `first!`, and they are the reason the gate exists.

**Risk.** Low. The error now names `Admits` in the trait path; the message and label are preserved.

### P2. A scoped bin (run)

**Source.** `Managed`/`runManaged`: "enforcing that no acquired resources leak" (`Managed.hs:308-310`). `forkManaged` ties producer threads to scope (`Prelude.hs:42-48`).

**Our gap.** `threads` requires `W: Send + Sync + 'static` and spawns detached threads (`src/lib.rs:469-476`, `loop-proto/src/lib.rs:67-74`). `Threads::cancel` is the default no-op, so a cancelled query keeps running after `Effects` returns. Probe 1 shows the run returning at 10 ms with one request thread still alive.

**Change (prototyped):**

```rust,ignore
pub fn scoped<'env, W: Sync, Req: Request<W> + Send + 'env, Out>(
    world: &'env W,
    run: impl for<'scope> FnOnce(ScopedThreads<'scope, 'env, W, Req>) -> Out,
) -> Out   // std::thread::scope inside: every request thread is joined before return
```

It borrows a world from the stack (the probe's world is `Borrowed<'_>(&AtomicUsize)`) and returns with zero live threads.

**Cost.** About 45 lines. **Risk / price.** The return waits for the slowest uncancellable request: 300 ms in the probe against 10 ms for `threads`. That is the honest cost of no-leak without real cancellation, so keep `threads` and offer `scoped` alongside. Real cancellation needs executors that poll a flag; a scope does not provide that.

**Refuted part.** `Managed` as a general resource monad for bins. Rust's ownership and `Drop` already give the bracket, and the borrow checker rules out `with`'s escape hazard (`Managed.hs:281-303`). Only thread lifetime needed a scope.

### P3. `direct` reuses the loop's in-flight table (argued)

**Source.** One consumer (`MVC.hs:156-159`).

**Our duplication.** `direct`'s `pump` (`src/lib.rs:1683-1706`) re-implements what `Flights` does (`338-391`): numbering, the bin-id to slot map, cancelling forsaken queries, and draining at the end. The `traced` vs `direct` agreement tests are meant to check the macro ("That is the macro's correctness", `1677`). Today they also check two hand-synced copies of loop logic against each other.

**Change.** Extract `Flights` plus one step of `drive` into a `Pump<B, Req>` with `start(asks)`, `orphan(seqs)`, `next() -> Option<(Seq, Got)>` and `finish()`. `drive` and `direct` both use it; `direct` maps `Seq` to `Slot` the way `Plans::owner` does.

**Removes.** One loop body. **Cost.** Low. **Risk.** `direct`'s drain differs today in one respect: it stops when `flying` is empty, while `Flights::finish` waits for non-queries. Unifying makes them identical, which is the stated intent.

### P4. Per-resource kinds instead of a Controller concept (gap run, change argued)

**Source.** A Controller is an independent source. `c1 <> c2` interleaves sources while each keeps its own order (`MVC.hs:143`, `Concurrent.hs:81-97`). In our lattice that output is `Per<AnyOrder, ConsistentOrder>` (`src/lib.rs:987`): sources commute with each other, not with themselves.

**Our gap.** A kind is a property of one line, ordered `query < commute < command`. The real structure is a commutation relation between pairs of lines (the `Kind` docs cite Kammar and Plotkin for the three properties, `src/lib.rs:232-234`).

A read from an outside source (stdin, a socket, a click queue) consumes, so it cannot be a `query`. Two reads do not commute, so it cannot be a `commute`. It must be a `command`, and "nothing, while a command runs" (`src/lib.rs:1502-1507`) then holds back every other request of the plan. Probe 2 shows it: the price query is held until the user types (`held() == 1`), and the plan takes 1010 virtual ms instead of 1000. `Cached` also stops sharing for the whole wait (`src/lib.rs:666, 676-680`).

**Change:**

```rust,ignore
protocol! { ...; pub trait World {
    command(stdin) NextLine(NextLine) -> String = next_line;
    command(db)    Save(Row)          -> ()     = save;
    query(db)      Load(Key)          -> Row    = load;
    query          Price(Sku)         -> u64    = price;   // untagged: resource 0, today's meaning
}}
pub struct Res(pub u16);
pub enum Kind { Query(Res), Commute(Res), Command(Res) }
// Cx::release: `command: BTreeMap<Res, Slot>`. A command on r starts once everything on r
// asked before it is answered; nothing on r starts while it runs; other resources proceed.
// Cached: one epoch per resource. Flights: unchanged (cancel reads only Query/non-Query).
```

**Removes.** The need for a new "source" concept (mvc's Controller). An outside source becomes a `command(src)` that a plan re-asks, and it no longer blocks anything else. It also enables the next two proposals: a product of sub-plans is arrival-order independent in its world effects exactly when their commands touch disjoint resources.

**Cost.** Medium: `protocol!` grammar, `Kind`, `Cx::release`, `Cached`. **Risk.** Tags are unchecked claims, like kinds today. A wrong tag silently reorders world effects. Mitigation: the existing practice of running under a reversing bin and comparing (`src/lib.rs:484-485`), swept per resource.

### P5. `each!` with an early-exit fold, admitted by its contract (argued)

**Source.** foldl's `Fold` is the shape of our machines (`Foldl.hs:237-238`), and affine-cat already has its Applicative (`Pair`). What mvc/foldl lack, and we have, is a contract saying when a fold may read arrivals in arrival order. affine-cat states the law: a consumer that is commutative and safe to stop early answers rightly for any arrival order (`repo/src/src/machines.rs:1200-1203`).

**Our gap.**
- `each!` waits for all answers and gives them in asking order (`Waitable for Vec<Handle<R>>`, `src/lib.rs:1314-1322`).
- "Any supplier has stock" can only stop early with `first!` over a `Vec`. That marks the plan `Races`, which `Effects` refuses (`src/lib.rs:1803-1827`), so it must run `Recorded`.
- Yet `any` gives the same answer in every arrival order. The only schedule-dependent effect is which queries get cancelled, and cancelling a query "changes nothing" (`src/lib.rs:237-240`).

**Change:**

```rust,ignore
let any_in = each!(skus, |s| Stock(s), any(|b: &bool| *b));   // third argument: a Machine over answers
// lowers to a Waitable `Folding<R, M>`: on each resume, feed newly filed answers in arrival
// order (Cx already numbers arrivals, src/lib.rs:1465, 1523-1525) if M's consistency clause
// admits AnyOrder, else in asking order; ready when M stops or all are filed; on stop,
// forsake the rest (queries cancelled, src/lib.rs:1534-1556). Plan stays `Blind` iff M admits
// AnyOrder; `find` (which match came first) is ConsistentOrder and is refused or marked Races.
```

**Removes.** `first!`-over-`Vec` and `Recorded` for searches, quorums and any/all.

**Cost.** Medium: the macro's `each!` arm (`plan-macro/src/lib.rs:926-947`), a shadow `Wait` impl, and a `Waitable`.

**Risk.** The blindness claim rests on the fold's contract, which is affine-cat's checked lattice rather than a new claim.

**Refuted variant.** "A foldl Applicative over sub-plans" (`each!` over `call!`s). foldl's `<*>` is a product of consumers of **one** stream (`Foldl.hs:275-284`). A product of sub-plans is a product of processes, each with its own requests. Run on one `Cx`, the order in which their commands reach the world depends on which answers arrive first: resumption order follows arrivals, and `release` starts commands in asking order. Such a product is therefore not `Blind` unless its commands are on disjoint resources (P4). Do P4 first. Then a `both!(call!(p), call!(q))` is sound under a type-level disjointness check, or a stated claim.

### P6. Replay as a bin (argued)

**Source.** In mvc, replay is the same Model fed a recorded input. Make ours the same loop fed by a recorded bin.

**Change.** `Replaying<'l>: SinBin` whose `start` checks the next `Asked` event and whose `next` gives the next `Arrived`. It records a divergence in a shared cell and returns `None` to stop.

**Blocker.** The log is in the logic's numbers, which may repeat across ports (`src/lib.rs:338-339`). So the log must also carry the loop's id: `Event::Asked(id, seq, req)`.

**Removes.** `replay`'s own walk (`1085-1119`). Replay then exercises orphaning and cancellation too, which the current walk skips: it reads only `asks.split().0`, so orphans go unchecked. **Cost.** Medium. **Risk.** Log format change.

### P7. Layers: a protocol line answered by a plan (argued)

**Source.** pipes' request category: `f >\\ p` "replaces each request in p with f" (`Core.hs:436-455`), where `f` may itself request upstream. Handlers compose associatively with `request` as identity (`Core.hs:336-351`).

**Our gap.** A `World` method is an impure function. Cross-cutting policy is written at each call site: checkout's retry is `call!(tries::<Hold>(..))` on each step (`examples/checkout.rs:403-440`).

**Change:**

```rust,ignore
pub trait Layer { type Upper: Kinded; type Lower; type P: Plan<Req = Self::Lower>;
                  fn handle(req: Self::Upper) -> Self::P; }
pub struct Over<L: Layer, M> { logic: M, handlers: Plans<Seq, L::P> }
// each Upper request starts a handler instance; its Out is filed as the logic's answer
```

**Removes.** Per-site wrappers; makes retry, timeout and auth composable.

**Cost.** High. **Risk.** Three. An upper line's kind must be justified by its handler's lower requests: a `query` handled by commands is a lie. Concurrent handlers interleave lower commands by arrival, the same issue as P5, so it needs P4. pipes' associativity holds because its handlers are synchronous; ours would need its own proof.

### P8. A bin Monoid (argued; low priority)

**Source.** `Controller <>`; `Decidable Output`'s `choose` routes a sum to two sinks (`Concurrent.hs:130-134`).

**Change.** Split a bin into an `Exec<Req>` (start, given an `Output` to post into) and one shared mailbox (the Controller). `choose(prism, exec_a, exec_b)` is then trivial, and all executors post into one channel.

**Wall.** `SinBin::next` is a blocking pull with no readiness test, so two bins cannot be merged without a thread per side or a shared channel. Haskell gets this from STM `orElse`. And `Sim`/`Inline` (virtual or chosen time) cannot share a mailbox with `Threads` (real time) without losing determinism. A Monoid exists only within one time domain. No current example needs mixed execution, so this ranks last.

### Also evaluated and declined

- **pipes' `Proxy` as the type of our feedback loop.** Refuted as a runtime type: one request outstanding (`Internal.hs:73`) and lockstep composition (`Core.hs:679-684`) cannot express `spawn!`. Useful as a spec: a plan that asks one thing at a time is a `Client`, and `direct` over `Inline` is `runEffect (handler >\\ client)`. The `traced`/`direct` agreement test is the "defunctionalized machine = free-monad interpretation" check the [free] post's decoupling suggests.
- **Model as a Pipe instead of `BlackboxMachine`.** No change. `plan!` is already our Pipe/ListT authoring form, kept until `Plans::start`, which is mvc's own advice (`MVC.hs:322-324`). Rust has no stable coroutines whose state is `Clone + Debug` data, which is why the macro exists.
- **One contract-directed adapter instead of `Ordered`/`Raced`/`Racing`/`Keyed`.** Possible (a trait on the consistency clause picking the adapter type). I judge the payoff low: mvc's analogous knob, `Buffer`, is also an explicit choice (`Concurrent.hs:320-326`). `Racing` exists only because racing is not in the lattice (`src/lib.rs:299-302`); it could be `Raced` plus a type flag. Fixing probe 3 (machines' asks carrying kinds) matters more than merging names.
- **Controllers as a new concept.** Declined in favour of P4, which adds a tag, not a type.

---

## 5. Walls: where mvc does not transfer

1. **No effect typing in Rust.** mvc's purity is the `Identity` base monad (`MVC.hs:331`). Ours is a convention. Partial guards we have: plan state must be data with no borrows (`plan-macro/src/lib.rs:22-25, 80`), schedule sweeps, and `replay`'s divergence check. A machine that does IO in `step` is caught only empirically.
2. **Feedback breaks mvc's laws.** mvc's Category on Models composes sequentially because input and output are different streams. Our machine is `Got -> [Req]` inside a loop, and two such machines do not compose in sequence within one loop. What does compose for us is parallel (`Wiring` by variant, `Plans` by key) and Kleisli (`call!`). mvc's clean replay (re-feed the inputs) does not transfer: our inputs depend on our outputs, so replay must check requests.
3. **Nothing in flight in mvc; something always in flight in ours.** mvc's Views complete before the next input (`MVC.hs:393-400`). So it never faces "the logic stopped while a charge is pending". Our drain/cancel rules (`src/lib.rs:365-390`) are irreducible.
4. **Merging needs a readiness primitive.** `Controller <>` is STM `orElse` (`Concurrent.hs:83-87`). Our bins pull and block. Any edge Monoid needs a shared channel or polling (P8).
5. **CPS resources versus RAII.** `Managed` is `forall r. (a -> IO r) -> IO r` (`Managed.hs:136`). Rust expresses it (the prototype uses `for<'scope>`), but nested closures do not compose as pleasantly as `do`. RAII is the idiom. Only thread lifetime needed the CPS form.
6. **Prisms.** `handles`/`keeps` take van Laarhoven traversals, which are rank-2. Rust has none, so `protocol!` generates the prisms (`From<R>`, `Asked::from_got`). That is a fine substitute because our sums are closed and generated.

---

## 6. The runs

Original tree: `cd /home/claude/effects-proto && cargo test -q --release --offline` gives 0 + 7 + 8 + 10 + 7 + 8 + 2 passing unit/integration tests and 7 doctests, all ok.

Copy (`/tmp/effects-proto-mvc`), after P1 and P2 and the new `tests/mvc.rs`:

```
$ cargo test -q --release --offline 2>&1 | grep -E "test result|error"
test result: ok. 0 passed ...
test result: ok. 7 passed ...
test result: ok. 8 passed ...
test result: ok. 10 passed ...
test result: ok. 4 passed ...      <- tests/mvc.rs
test result: ok. 7 passed ...
test result: ok. 8 passed ...
test result: ok. 2 passed ...
test result: ok. 7 passed ...      <- doctests, incl. compile_fail ones
```

```
$ cargo test -q --release --offline --test mvc -- --nocapture --test-threads=1
scoped: returned after 300.425131ms with 0 request thread(s) still running
threads: returned after 10.300479ms with 1 request thread(s) still running
raced machine: returned after 300.296952ms
started: [NextLine(NextLine)]; held behind it: 1
answer Some((7, 100)) after 1010 ms of virtual time
test result: ok. 4 passed; 0 failed
```

What each probe witnesses:

- **Probe 1** (`leak::*`). A plan spawns a 10 ms and a 300 ms query and finishes on the short one.
  - Under `threads`, the run returns at 10 ms with the long query's thread still running: cancel is a no-op there.
  - Under `scoped`, it returns at 300 ms with none running, and the world is borrowed from the stack.
- **Probe 2** (`source_as_command`). An outside source as a `command` holds back an unrelated query: `held() == 1`, and 1000 + 10 virtual ms instead of max(1000, 10).
- **Probe 3** (`raced_kinds`). A `Raced` machine asks the same two protocol `query` naps and stops at the first answer. The run waits the full 300 ms, because `Beat for Vec<(Seq, Req)>` calls every request a command (`src/lib.rs:269-274`). An earlier version of probe 1 written as a `Raced` machine failed for exactly this reason. That is how I found it.

The refusal of racing logic under the merged loop, checked by compiling a scratch example (then deleted):

```
error[E0277]: this logic depends on which answer came first, and this loop does not record arrivals
   --> examples/race_refused.rs:21:52
    |  ... ^^^^ it races (`first!`, or `Racing`)
```

P3 through P8 are argued, not run.

---

## 7. Terminology audit: app state (Model) versus the bin (edge)

mvc's own split agrees with the user's: the Model holds the state; Views, Controllers and `Managed` resources are the edge, and the bin is the edge's pair (`Prelude.hs:145-147`). I found **no place that calls bin state "app state" outright**. The places that blur the line:

| Where | What it says | Why it blurs | Suggested wording or change |
|---|---|---|---|
| `src/lib.rs:1455-1456` (`Cx` doc) | "A plan instance's side of the world" | `Cx` is model state (the plan's ledger). In this crate "world" names the edge (`src/lib.rs:9`, `465-476`) | "A plan instance's ledger: what it asked, what it awaits, what was filed for it. Plain data, like the plan's own state." |
| `src/lib.rs:1461-1464, 1470` (`Cx` fields `held`, `flying`, `command`, `cancel`) | an in-flight table inside app state | Needed: correlation and program order are the plan's semantics. But it sits beside the edge's in-flight table (`Flights`, `338-350`) under the same word, "flying" | rename `flying` to `awaiting`; say in the `Flights` doc that it is the edge's table and `Cx`'s is the plan's |
| `src/lib.rs:1833-1834` (`Plans::draining`) | finished instances' requests still held behind a command | app state that holds work the world still owes | fine semantically (program order); document it as the model's obligation, not bin state |
| `src/lib.rs:13-18, 104-107`; `examples/app.rs:113` ("order needed: put in order, 8 in flight") | `Ordered`'s window as an in-flight count | a throughput knob inside the `App` struct, in edge language. It is legitimately the model's: it bounds the model's own reorder buffer, which `Capped` cannot do (`Capped` counts running requests, not answers owed to the logic) | "at most `window` answers owed to the logic" |
| `examples/app.rs:1` | "A whole app ...: a protocol, a world (real and mock), two machines, a wiring" | "app" here includes the world (edge), while `App` (`:111`) is the model | "A whole program in this style: ..." |
| `loop-proto/src/lib.rs:3-7` (adjacent crate) | "The impure side (the "sin bin") is a Faucet" | conflates the bin (`SinBin`, `:43-52`) with the loop (the faucets `raced`/`logged`). In `effects-proto` the faucet is `Effects` and the bin is the `SinBin` | "The impure side is a sin bin ([`SinBin`]); the loop that drives it is a [`Faucet`] ..." |

Correct as written and worth keeping:
- `src/lib.rs:9-12, 19` (bins and tuners "at the bin", "Nothing to do with the logic's laws").
- `src/lib.rs:338-339` (`Flights`, the loop's own numbers).
- `src/lib.rs:1271` and `tests/checkout.rs:178` (the plan's or run's state as data).

---

[mvc-post]: https://www.haskellforall.com/2014/04/model-view-controller-haskell-style.html
[scalable]: https://www.haskellforall.com/2014/04/scalable-program-architectures.html
[catpat]: https://www.haskellforall.com/2012/08/the-category-design-pattern.html
[free]: https://www.haskellforall.com/2012/06/you-could-have-invented-free-monads.html
[threads]: https://www.haskellforall.com/2013/06/from-zero-to-cooperative-threads-in-33.html
