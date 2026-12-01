# Agda foundations for the effects design: what is proved, assumed, refuted

The files are in `agda/` beside this directory's `docs/`; `agda/check.sh` checks them against
the crate's own `agda/` (which they import), with `--safe --without-K` and builtins only.

**Status of this report.** It was written against the prototype this module grew from, so
its Rust citations (`lib.rs` line numbers, `plan-macro/src/lib.rs`) are to that tree, and its
section 8 lists what was wrong there. Each item of section 8 is now resolved in the code as
follows; the Agda is unchanged.

| section 8 item | resolution here | witness |
|---|---|---|
| 1. `Cached` unsound with a command | caches only `query` lines, per resource, emptied at each command's start and end | `tests/experimental_kinds.rs`, `tests/experimental_resources.rs` |
| 2. "a query commutes" too weak for cancelling | three kinds: only a `query` (read-only) is cancelled; `commute` and `command` still run | `tests/experimental_kinds.rs` |
| 3. commutation must cover answers | stated in the `Kind` docs; the reversing-bin test remains the check | `tests/experimental_plans.rs` (mislabelled) |
| 4. `LogOrder = ConsistentOrder` false | the recorded loop provides `AnyOrder` (`Arrivals`); racing is gated by the tape, outside the lattice | `compile_fail` doctests of `Racing` and `Plans` |
| 5. `Ordered` and "any permutation" with feedback | unchanged: the adapter's contract is read as "any causal order" | the theorem a2 below |
| 6. `Strict` for racing plans too strong | racing logic's need is `AnyOrder` with its own idempotence (`Racing`) | — |
| 7. `EndsOrStalls` for logic that keeps asking | `Arrivals` claims `AnyEnding` | — |
| 8. exit clause after cancellation | open: `Arrivals` still claims `CanExitEarly` | — |
| 9. `replay` compares numbers only | it compares the request too | `tests/experimental_quotes.rs` |
| 10. a lost orphan blocks later commands | orphans and race losers taken by value are let go (`Cx::forsake`) | `tests/experimental_kinds.rs` |

Marks used below: **proved** = type-checked under `--safe --without-K`, no postulates, no holes,
termination and positivity checking on (transcript in section 2). **refuted** = a counterexample is
type-checked. **stated** = written down, not proved. **argued** = reasoning only. **[read]** = I read
the Rust source; nothing was run in Rust.

## 1. Verdict in five lines

1. Nine new Agda files (1,856 lines) and six crate files they import all check; `check.sh` exit 0. Priorities a, c, d, e and i are machine-checked; b, f, g, h too; j was not attempted.
2. The crate's contract lattice is the spine: `Spine.typing-sound` proves that `Meet`'s order is sound for `Square`'s sameness of arrivals, and each construct is stated as "gives this corner, so every fold whose step keeps that corner's laws gets one answer under every schedule".
3. The in-order adapter is proved for every schedule, with feedback and a window: what the logic is given is a prefix of the FIFO reference run, and it stalls only on its oldest request. The assumption is that the world is a function of the request.
4. Five claims of the design are false as written, each with a checked counterexample: `Cached` in front of a world with a command; "a query commutes with queries" as the condition for cancelling; the adapter's `AnyOrder` read as "any permutation" when there is feedback; a recorded live run giving `ConsistentOrder`; schedule-independence of `first!`.
5. Yoneda on Poly is a theorem here only in a small, trivial form. It does not explain why the continuation is data. The theorem that does is Lambek's lemma for the free monad plus "lens out of S·y^S = coalgebra"; defunctionalization itself is not Yoneda.

## 2. Toolchain and transcript

Agda was not installed. I ran, in this order:

```
which agda                         # not found
(sudo -n apt-get update || apt-get update)
(sudo -n apt-get install -y agda agda-stdlib || apt-get install -y agda agda-stdlib)
which agda                         # /usr/bin/agda
agda --version                     # Agda version 2.6.3
```

* Agda 2.6.3 (Ubuntu package `agda 2.6.3-1build1`). Standard library 1.7.3 (`agda-stdlib 1.7.3-1`, at `/usr/share/agda-stdlib`).
* The standard library is installed and **not used**. Every file imports Agda builtins and the crate's own `Prelude`, which is the convention of the crate's newer files (`Square`, `Lattice`, `Meet`, `Keyed`).
* Flags: `--safe --without-K` on every file, in the pragma and on the command line. `--without-K` is not needed by any proof; it is the crate's convention and costs nothing here. No `--guardedness`, no cubical.
* Command per file, from `agda/` here: `agda --safe --without-K -i ../../../../agda -i . FILE.agda`.
* Re-run everything: `agda/check.sh` (exits non-zero on a failure). It imports the crate's `agda/{Prelude,Square,Lattice,Behaviour,Meet,Keyed}.agda` directly. When this report was written they were copies, compared byte for byte with the crate's; the transcript below is that run.

The final run (`./check.sh > check.log 2>&1`, exit status 0), complete except that absolute
paths are shown as `<crate>` (the crate's root) and `<corpus>` (the directory the corpus was
checked in):

```
$ agda --version
Agda version 2.6.3
$ dpkg-query -W agda-stdlib
agda-stdlib	1.7.3-1
# the standard library is installed but not imported: every file uses Agda builtins only
same  crate/Prelude.agda = <crate>/agda/Prelude.agda
same  crate/Square.agda = <crate>/agda/Square.agda
same  crate/Lattice.agda = <crate>/agda/Lattice.agda
same  crate/Behaviour.agda = <crate>/agda/Behaviour.agda
same  crate/Meet.agda = <crate>/agda/Meet.agda
same  crate/Keyed.agda = <crate>/agda/Keyed.agda
$ agda --safe --without-K -i crate -i . crate/Prelude.agda
Checking Prelude (<corpus>/crate/Prelude.agda).
exit 0: ok crate/Prelude
$ agda --safe --without-K -i crate -i . crate/Square.agda
Checking Square (<corpus>/crate/Square.agda).
exit 0: ok crate/Square
$ agda --safe --without-K -i crate -i . crate/Lattice.agda
Checking Lattice (<corpus>/crate/Lattice.agda).
exit 0: ok crate/Lattice
$ agda --safe --without-K -i crate -i . crate/Behaviour.agda
Checking Behaviour (<corpus>/crate/Behaviour.agda).
exit 0: ok crate/Behaviour
$ agda --safe --without-K -i crate -i . crate/Meet.agda
Checking Meet (<corpus>/crate/Meet.agda).
exit 0: ok crate/Meet
$ agda --safe --without-K -i crate -i . crate/Keyed.agda
Checking Keyed (<corpus>/crate/Keyed.agda).
exit 0: ok crate/Keyed
$ agda --safe --without-K -i crate -i . Base.agda
Checking Base (<corpus>/Base.agda).
exit 0: ok Base
$ agda --safe --without-K -i crate -i . Ordered.agda
Checking Ordered (<corpus>/Ordered.agda).
exit 0: ok Ordered
$ agda --safe --without-K -i crate -i . Spine.agda
Checking Spine (<corpus>/Spine.agda).
exit 0: ok Spine
$ agda --safe --without-K -i crate -i . Plans.agda
Checking Plans (<corpus>/Plans.agda).
exit 0: ok Plans
$ agda --safe --without-K -i crate -i . Race.agda
Checking Race (<corpus>/Race.agda).
exit 0: ok Race
$ agda --safe --without-K -i crate -i . Tuners.agda
Checking Tuners (<corpus>/Tuners.agda).
exit 0: ok Tuners
$ agda --safe --without-K -i crate -i . Cancel.agda
Checking Cancel (<corpus>/Cancel.agda).
exit 0: ok Cancel
$ agda --safe --without-K -i crate -i . Poly.agda
Checking Poly (<corpus>/Poly.agda).
exit 0: ok Poly
$ agda --safe --without-K -i crate -i . Defun.agda
Checking Defun (<corpus>/Defun.agda).
exit 0: ok Defun
$ grep -nE 'postulate|\{!|TERMINATING|NON_TERMINATING|NO_POSITIVITY|primTrustMe|type-in-type|--allow-unsolved|--cubical|--guardedness|--sized' *.agda crate/*.agda
(no match)
$ head -1 of each file (the OPTIONS pragma)
Base.agda: {-# OPTIONS --without-K --safe #-}
Cancel.agda: {-# OPTIONS --without-K --safe #-}
Defun.agda: {-# OPTIONS --without-K --safe #-}
Ordered.agda: {-# OPTIONS --without-K --safe #-}
Plans.agda: {-# OPTIONS --without-K --safe #-}
Poly.agda: {-# OPTIONS --without-K --safe #-}
Race.agda: {-# OPTIONS --without-K --safe #-}
Spine.agda: {-# OPTIONS --without-K --safe #-}
Tuners.agda: {-# OPTIONS --without-K --safe #-}
0 failed
```

## 3. The lattice as spine

How the repo presents it (followed, not re-modelled). The word "Boom" appears in one place,
`agda/Square.agda`: the idempotence and order clauses span four corners, three of which are the
Boom hierarchy's list, bag and set; the fourth ("idempotent in place, fixed order") is finer
than a band (`Square.not-a-band`). `Square.Same u c` is the sameness of arrival lists a pair of
clauses allows, and `Square.Laws.exact` says a fold is blind to it exactly when its step keeps
that corner's laws. `Meet.agda` holds the four clauses as data and `Sat` (the crate's
`Satisfies`) as the product order; `Lattice.agda` holds finiteness (subsets of three atoms) and
exit (two bits). This matches the owner's description, with one difference: the fourth corner
exists and is not a Boom level.

What was missing in the repo and is added in `Spine.agda`: a proof that `Meet`'s order is sound
for `Square`'s semantics (`Spine.le-same`), and from it one typing theorem
(`Spine.typing-sound`):

> If a source gives corner (u, c) relative to a reference list, and a fold's step keeps the laws
> of a need (nu, nc) with nu ≤ u and nc ≤ c in `Meet`'s order, then under every admissible
> schedule the fold ends where it ends on the reference list.

`Per` is outside this theorem (flat clauses only). Finiteness and exit are data in the tables
below; their semantic content here is limited to `Spine.exit-absorbing`, `Cancel.cancelled-exit`
and `Spine.KeepsAsking.echo-endless`.

Corners, in `Meet`'s names: list = ⟪noRetries, cons⟫ (`RepeatsMatter, ConsistentOrder`), bag =
⟪noRetries, any⟫, set = ⟪mayRepeat, any⟫, fourth = ⟪mayRepeat, cons⟫.

| construct | Needs (of its input) | Provides | soundness theorem | status |
|---|---|---|---|---|
| Raw bin, each answer once (`Effects`, `Raced`) | of the world: a reference list of answers exists | bag | `Spine.bag-gives`, `Spine.raced-bag-fold` | proved, taking "the arrivals are a rearrangement of the reference" as the definition of the source; not derived from a schedule model |
| Raw bin, answers may repeat | same | set | `Spine.set-gives`, `Spine.raced-set-fold` | proved, same caveat |
| `Ordered`, no feedback; `map_async` | of arrivals: bottom in both clauses (any order, any repeats, strays); every number arrives at least once. Of the world: a function of the request | list (top) | `Ordered.NoFeedback.map-async-is-map`, `Spine.OrderedSource.ordered-gives-list`, `Spine.OrderedSource.ordered-any-fold` | proved |
| `Ordered`, with feedback and window | same, without "every number arrives" | a prefix of the FIFO reference run | `Ordered.run-ref`, `Ordered.ordered-prefix`, `Ordered.ordered-whole`, `Ordered.head-waiting`, `Spine.OrderedSource.ordered-feedback-fold` | proved for every schedule |
| `Ordered`'s need conversion | n ↦ ⟦mayRepeat, any, n.fin, n.exit⟧ | g ↦ ⟪noRetries, cons, g.fin, g.exit⟫ | `Spine.ordered-adjoint`: `Sat (ordG g) n ⇔ Sat g (ordN n)`; `Spine.arrivals-not-strict`, `Spine.arrivals-ordered-strict` | proved (poset level) |
| `Ordered` read as "blind to any permutation of arrivals" with feedback | | | `Spine.PermutedFeedback.permuted-feedback` | **refuted** |
| `Keyed` | of arrivals: bottom | `per anyO consO` | consumer side only: `Keyed.MapOfStates.key-order-irrelevant` (crate) | stated; the adapter is not modelled |
| Independent `ask!`s, `each!` (one group) | of arrivals: nothing (slots put answers in program order). Of the world: queries commute, answers included (`QueriesCommute`) | to the continuation: list. To the world: queries as a bag | `Plans.Core.Sound.exec-is-seq`, `Plans.Core.Sound.plan-is-seq`, `Plans.Core.Sound.queries-bag-level` | proved |
| Command barrier | of the world: nothing about commands | to the world: commands in program order (list) | `Plans.Logged.commands-in-program-order`, `Plans.Core.Sound.plan-is-seq` | proved |
| A command tagged `query` | | | `Plans.Mislabelled.wrong-tag-visible` | **refuted** |
| `first!` | list order of arrivals. Exact corner of the fold: fourth (⟪mayRepeat, cons⟫). Prototype says `Strict` | a sum that depends on the schedule | `Spine.first-unsound-bag`, `Spine.first-unsound-set`, `Spine.first-sound-stutter`, `Race.Example.first-sees-schedule` | proved / **refuted** above the list side |
| `Recorded` / `replay` | a log | for one log: list. Across live runs: no fixed order | `Race.Loop.live-is-replay`, `Race.replay-determined`; `Race.Example.recorded-not-consistent` | proved; the `ConsistentOrder` claim **refuted** |
| `Cached` | of the world: a function of the request | unchanged | `Tuners.Cached.cached-is-world`, `Tuners.Cached.cached-invisible`; `Tuners.Stateful.cached-visible` | proved; **refuted** for a world with state |
| `Capped` | nothing | unchanged | `Plans.Core.Sound.capped-is-seq`; the `Ordered` theorems hold for every schedule, so for capped ones | proved (untimed) |
| Cancellation | of the logic: the arrival is dead. Of the world: the request is read-only. Of the consumer: does not need the whole | a part: `prefixG` (`SoFar`) | `Cancel.Logic.dead-arrivals-invisible`, `Cancel.World.orphan-readonly`, `Cancel.cancelled-exit`; `Cancel.QueryNotEnough`, `Cancel.CommandOrphan` | proved; "query is enough" **refuted** |
| The loop's finiteness | | must contain `never` for logic that keeps asking | `Spine.KeepsAsking.echo-endless` | proved that the reference run has n answers for every n; the step to the atom `never` is argued |

One finding the table makes visible: the lattice is used twice. Answers flow to the logic, and
the four clauses describe that stream. Requests flow to the world, and the same corners describe
what the world may assume: between barriers the queries reach it as a bag (so its step must
commute), commands reach it as a list, a cache removes repeats (so it must not care about
repeats or about what ran between), and cancellation removes items (a law that is not in the
lattice at all: "dropping it changes nothing", i.e. read-only). The crate has no contract for the
request stream; the `query` tag is standing in for one.

## 4. Claims

"Assumptions" names module parameters and hypotheses; section 5 lists them all.

| # | claim | file:name | status | assumptions used | this says | this does not say |
|---|---|---|---|---|---|---|
| a1 | Reorder buffer, no feedback | `Ordered.NoFeedback.map-async-is-map` | proved | `w`; `noask`; every assigned number occurs in the schedule | Whatever the order, repeats and stray numbers, if every asked number occurs at least once, the answers given are exactly `map w rs`. | Nothing about a world with state, about `Break`, or about Rust's offset arithmetic (a slot here carries its number). |
| a2 | Reorder buffer, feedback, window | `Ordered.run-ref`, `Ordered.ordered-prefix` | proved | `w` | For every schedule, the list given to the logic equals the first k answers of the one-at-a-time FIFO run, and the adapter's state is that run's state. | That anything is ever delivered (the empty schedule delivers nothing); that the window bounds what is in flight (not proved). |
| a3 | Stall, never a wrong order | `Ordered.head-waiting`, `Ordered.ordered-whole` | proved | `w` | After each arrival the adapter is empty or its oldest slot is unanswered; if nothing is in flight or waiting, the list given is the whole reference run. | Liveness with feedback under a fair schedule (stated, not proved). |
| a4 | Adapter is blind to any permutation of arrivals, with feedback | `Spine.PermutedFeedback.permuted-feedback` | **refuted** | none | Schedules `[0,1]` and `[1,0]` are the same bag and give `[0,5]` and `[0]`: an answer that comes before its question is dropped. | That real loops do this: an honest loop never delivers an answer before its request. The true statement is a2. |
| b | Product independence | `Plans.Core.Sound.exec-is-seq`, `Plans.Core.Sound.plan-is-seq` | proved | `QueriesCommute`; one request is one atomic world step | A plan of groups (independent asks, `each!`) gives the same result and leaves the same world under every schedule as when run one request at a time in program order. | Nothing if a query's effect overlaps another's in time (atomicity is assumed); nothing about `spawn!` or about several plan instances at once. |
| c1 | Barrier: commands in program order | `Plans.Logged.commands-in-program-order` | proved | `QueriesCommute` on the base world | Under every schedule the world ran the same commands in the same order as the sequential run. | That two commands to unrelated services need ordering; it only shows the barrier is sufficient. |
| c2 | A command tagged `query` | `Plans.Mislabelled.wrong-tag-reorders`, `Plans.Mislabelled.wrong-tag-visible`, `Plans.Mislabelled.wrong-tag-not-commuting`, `Plans.Mislabelled.state-commutes` | **refuted** (counterexample) | none | On a counter, `(Next, Next)` gives `(1,0)` when the second runs first and `(0,1)` in program order; with the right tag `(0,1)` both ways. The world's state commutes there and its answers do not. | That a wrong tag is always visible. |
| d1 | `first!` sees the schedule | `Race.Example.first-sees-schedule`; `Spine.first-unsound-bag`, `Spine.first-unsound-set` | **refuted** (no independence) | none | Two schedules give `just 10` and `just 20`; no bag-level or set-level typing of `first` is sound. | Anything about time or deadlines. |
| d2 | Replay determinism | `Race.Loop.live-is-replay`, `Race.replay-determined` | proved | none (any machine, any world with state, any schedule) | The logic's final state is `feed` of the logic over the log; two live runs with equal logs end equal. | Divergence detection, `Break`, repeats in a log are not modelled. The proof is a short induction; the content is that the statement holds for every machine and world. |
| e1 | Plan = machine whose state is the rest of the plan | `Poly.lambek-inn-out`, `Poly.lambek-out-inn`, `Poly.Run.PlanMachine.plan-machine-runs` | proved | none | `out` and the constructors are inverse; the loop with enough fuel on the term-as-state gives the plan's result against any world with state. | That this state is data: it holds functions. |
| e2 | First-order machine simulates the term | `Defun.code-simulates`, `Defun.code-runs` | proved | `store` (every answer fits one value type); expression evaluators; no loops, no calls | A machine whose state is (code, environment) does, step for step, what the term `decode c ρ` does, and the loop gives the term's result. | Nothing about the Rust macro: `Code` is a stand-in language with `ret`, `ask`, `branch`. No `each!`, `first!`, `call!`. |
| e3 | "The state is data" | `Defun.Comparable.eq-sound` | proved | sound Bool equality tests on expressions and values | The state has a computable equality test that is sound. Precisely: the state type has no function fields, so it can be compared (and by the same structure copied or printed). | Completeness of the test (not proved); that the step function is data (it is one fixed function); serialization. |
| f1 | `Cached` invisible | `Tuners.Cached.cached-is-world`, `Tuners.Cached.cached-invisible` | proved | `w` (world is a function of the request); `eq-sound`; the cache starts valid | A cache holding only answers the world gave answers every request as the world would; every sequential plan gets the same result. | "One I/O per distinct request" (not proved); joining a running request (not modelled). |
| f2 | `Cached`, world with state | `Tuners.Stateful.cached-visible`, `Tuners.Stateful.command-lost-cached` | **refuted** | none | `Peek, Next, Peek` gives `(0,0,1)` direct and `(0,0,0)` cached; `Next, Next` leaves 2 direct and 1 cached. | |
| f3 | `Capped` invisible | `Plans.Core.Sound.capped-is-seq` | proved | `QueriesCommute` | A cap only refuses some scheduled steps, so the result is still the sequential one. For `Ordered` the same follows because its theorems hold for every schedule. | Anything with real time: a cap can change which side of a race or deadline wins. |
| g1 | Orphan's answer is never read | `Cancel.Logic.dead-arrivals-invisible` | proved | `Dead` (the arrival changes no state and asks nothing where it stands) | Removing dead arrivals from any log leaves the logic's final state unchanged. | That a given slot is dead; that is a property of the plan (after it finished, or a race loser), not derived here. Trivial proof; the definition of `Dead` is the content. |
| g2 | Orphan's request need not run | `Cancel.World.orphan-readonly`, `Cancel.World.readonly⇒commute` | proved | `ReadOnly` | A read-only request that does not run changes no later answer and not the world; read-only queries commute. | |
| g3 | "Safe when the orphan is a query" | `Cancel.QueryNotEnough.*` | **refuted** | none | `Hit` commutes with every query, yet cancelling an orphaned `Hit` changes a later `Report` from 1 to 0. | |
| g4 | Orphaned command | `Cancel.CommandOrphan.*` | **refuted** (as the design expects) | none | Cancelling an orphaned `Next` changes a later `Peek` from 1 to 0. | |
| g5 | Exit-clause condition | `Cancel.cancelled-exit` and three instances | proved (poset level) | none | A stream with arrivals removed is a part (`prefixG`); the needs it meets are exactly those not refused and not needing the whole: `CanExitEarly` and `AnyExit`, not `MustFinish`. | Any semantics of the exit bits beyond `Spine.early-exit-is-whole`. |
| h1 | `Meet`'s order is sound for `Square` | `Spine.le-same`, `Spine.typing-sound`, `Spine.schedule-independent` | proved | flat clauses (no `Per`) | See section 3. | Finiteness, exit, `Per`. |
| h2 | Need conversion | `Spine.ordered-adjoint` | proved | none | In the poset, the adapter's need is the pullback of its logic's need along "make the first two clauses top". | That the adapter really delivers that: a1 to a3 do. |
| i | Yoneda / Poly | `Poly.*` | see section 7 | | | |
| j | Feedback finiteness table | none | not attempted | | | |

## 5. Assumptions

Every assumption is a module parameter, a hypothesis of a theorem, or a record field. None is hidden in a postulate.

| assumption | where | what breaks without it |
|---|---|---|
| `w : R → T`: the world is a function of the request | `Ordered` (module parameter) | The answer to a request would depend on when it ran. The adapter orders deliveries, not executions; a1 to a3 then say nothing. Combining the adapter with a world with state needs `QueriesCommute` too; not proved. |
| The bin is honest: the arrival tagged n is the world's answer to request n | `Ordered` (built into `mark`/`drain`: a slot keeps its request) | Open item 1 of the design notes (an ordered port given another port's answer) is exactly a violation; the model cannot express it. |
| `noask`: the logic asks nothing more | `Ordered.NoFeedback` | `Ordered.NoFeedback.map-async-is-map` is about the no-feedback case only. |
| Every assigned number occurs in the schedule | `Ordered.NoFeedback.map-async-is-map` (hypothesis) | A lost answer: the result is a strict prefix (a2 still holds). |
| `window : ℕ` | `Ordered` | Nothing: the theorems hold for every window, 0 included. |
| `Source.Ok`, and for the raw bin "the arrivals are a rearrangement of (have the members of) the reference" | `Spine.bag-source`, `Spine.set-source` | These are what "exactly once" and "at least once" mean; they are not derived from a loop model. |
| `AsksU`, `AsksC`: the fold's step keeps its corner's laws | `Spine.typing-sound` | `Square.Laws.complete` (crate): a fold without the law is told apart by some pair of same arrivals. |
| One request is one atomic world step | `Plans.Core` (the type of `answer`) | Overlapping effects (the crate's `Events.StaleCounter.lost-update`). |
| `isCmd : Req → Bool` | `Plans.Core` | It is the tag; c2 shows a wrong one. |
| `QueriesCommute`: two queries in either order get the same answers and leave the same world | `Plans.Core.Sound` | `Plans.Mislabelled.wrong-tag-visible`. |
| When a group's schedule runs out, the rest runs in program order | `Plans.Core.exec` | A convention to make runs total; every complete run is still some schedule. |
| `eq`, `eq-sound`; the cache is valid at the start | `Tuners.Cached` | A cache that confuses two requests returns a wrong answer. |
| `Dead s a` | `Cancel.Logic` | An arrival someone waits for cannot be dropped. |
| `ReadOnly q` | `Cancel.World` | `Cancel.QueryNotEnough`. |
| `Natural α` | `Poly.yoneda-nat`, `Poly.only-apply`, `Poly.nat-is-lens` | Agda cannot derive naturality of a polymorphic function; without it the statements are false in a model with non-parametric functions. |
| `store`, `Val`, the three evaluators | `Defun` | An answer that cannot be stored cannot be kept across a wait (the Rust form: "values kept across a wait need a written type"). |
| Sound equality tests | `Defun.Comparable` | No comparison of states. |

## 6. Walls, and what is merely not done

Walls (cannot be proved in this setting):

* **Recursive plans (`call!` to itself) as terms.** `Free p A` is inductive: a plan that may recurse without bound is not an element of it, and `--safe` refuses the definition. The machine form survives: `Poly.Run.Machine.loop` runs any step function with fuel. So a recursive plan has a machine and a fuel-bounded run, and has a term only with a termination proof. That is a statement about the design: the machine is the general object, the term is the terminating special case.
* **Endless runs** (`Endless`, logic that keeps asking) need coinduction (`--guardedness`), which I did not use. `Spine.KeepsAsking.echo-endless` is the finite shadow: n answers for every n.
* **Equality of plans.** Two plans with pointwise-equal continuations are not provably equal without function extensionality, which `--safe` Agda lacks. All theorems here are about results of runs, where this does not arise. The universal property of the free monad is therefore cited, not proved.
* **Naturality from parametricity.** That a polymorphic driver is natural is a free theorem; Agda has no internal parametricity. It is a hypothesis wherever used.
* **Real time.** Deadlines, `Sim` latencies, and the effect of `Capped` on who wins a race are outside an untimed schedule model.
* **The Rust macro.** Nothing here is about `plan-macro/src/lib.rs`. `Defun.Code` is a three-instruction stand-in.
* **The world.** That a real service commutes, or is a function of the request, or is read-only, is a claim about something outside the model. It can only be a parameter.
* **"Which order."** The lattice can say "the same on every run"; it cannot say "the order things happened". A race needs the second. This is the ports report's wall 2, and section 8 item 4 gives its failing case.
* **Classical reasoning** was not needed anywhere. Every refutation is "assume the claim, derive ⊥" from closed computations.

Not done (no obstacle known): see section 10.

## 7. The Yoneda / Poly finding

For a reader who knows functors and natural transformations: Poly is the category whose objects
are functors of the form X ↦ Σ r. (Ans r → X) and whose maps are natural transformations; such a
map is the same as a "lens" (send each request forward, send each answer back). y^A is X ↦ (A → X).
Yoneda here says maps y^A → p are elements of p(A).

| claim | class | what was shown |
|---|---|---|
| A protocol is a polynomial p = Σ r. y^(Ans r) | definition, exact | `Poly.Poly`, `Poly.⟦_⟧`. Nothing to prove. The dependency of the answer type on the request is exactly what Rust lacks (the `unreachable!` arm, "no GADTs"). |
| A world without state is a section, i.e. a lens p → y | (a) theorem here | `Poly.world-is-lens-to`, `Poly.world-is-lens-from`, `Poly.world-is-lens-to-from`, `Poly.world-is-lens-from-to`, both round trips `refl`. Trivial. |
| A world with state is a coalgebra D → Π r. (Ans r × D), a "comodel"; running a plan against it is the pairing of a free monad with a cofree comonad | (b) citation, not checked: Plotkin and Power, "Tensors of comodels and models" (recall); Uustalu, "Stateful runners" (recall) | Here `Poly.Run.run` is just a definition by recursion. |
| A Moore machine is a lens S·y^S → q | (a) theorem here, and already in the crate (`Yoneda.Machine`) | `Poly.Moore.moore-to`, `Poly.Moore.moore-from`, `Poly.Moore.moore-from-to`, `Poly.Moore.moore-to-from`: lens = coalgebra S → ⟦q⟧S, `refl`. Known: Niu and Spivak, *Polynomial Functors*, ch. 4 (recall; cited in PRIOR-WORK.md, which I did not verify). |
| The crate's step `state × arrival → state × requests` is such a lens | (c) shape-resemblance | It is a Mealy machine with list output and one untyped answer enum. No square was checked. |
| A plan is an element of the free monad on p | definition; (a) for Lambek; (b) for freeness | `Poly.Free`; `Poly.lambek-inn-out`, `Poly.lambek-out-inn` proved. The universal property is cited (standard; not proved: needs extensionality). |
| Yoneda: maps y^A → p are p(A) | (a) theorem here, in two forms | `Poly.yoneda-lens-to`, `Poly.yoneda-lens-from`, `Poly.yoneda-lens-to-from`, `Poly.yoneda-lens-from-to` (`refl`, trivial); `Poly.yoneda-nat` (with naturality as a hypothesis). That every natural transformation between polynomial functors is a lens: `Poly.nat-is-lens` proves the determination; the full bijection needs extensionality (cited, Niu and Spivak, recall). |
| "Handing the answer to the continuation is the only thing that can be done" | (a) theorem here, about the driver, under a naturality hypothesis | `Poly.only-apply`: a natural family (A → X) → X is "apply to one fixed a". It says what a loop generic in the plan's result can do. It does not say anything about the step function of the logic. |
| Yoneda explains why the continuation is data (defunctionalization) | **demoted: (c) at most** | Yoneda relates a value to its CPS form, A ≅ ∀X. (A → X) → X: it goes from data to functions and back for a representable. Defunctionalization (Reynolds) replaces an open function space by a closed sum of closure shapes with one `apply`. What makes a plan's state data is that the code is finite and answers are storable (`Defun`: parameters `Code`, `store`), not a representability argument. No square involving Yoneda was found that yields `Defun.code-simulates`. |
| What does explain "plan → machine" | (a) theorem here | Lambek (`out` is inverse to the constructors: the plan is a coalgebra with the remaining plan as state) and lens = coalgebra (resume is one function `put : (s : S) → Ans (get s) → S`, which is the defunctionalized `apply`). Then `Defun` replaces the state by a first-order one and proves a simulation. |

## 8. Bugs and mis-statements found in the design or its notes

1. **`Cached` is unsound for any protocol with a command, and nothing gates it.** [read] `Cached` (lib.rs 373 to 424) keys on the request alone and never looks at `COMMAND`. Model: `Tuners.Stateful`: a second `Next` is answered from the cache and never reaches the world; a `Peek` after a `Next` is stale. The design note says the claim is "the world answers a request the same way each time"; with `command` lines in the protocol that claim is false by construction. Correct condition: the world is a function of the request, or: cache queries only, and empty the cache at every command (stated, not proved).
2. **"A query commutes with other queries" is too weak for cancellation.** The designed rule ("safe exactly when the consumer's exit clause is CanExitEarly and the orphan is a query") is refuted by `Cancel.QueryNotEnough`. The condition that works is read-only (`Cancel.World.orphan-readonly`), which also implies commutation (`Cancel.World.readonly⇒commute`).
3. **The commutation claim must cover answers, not only the world's state.** `Plans.Mislabelled.state-commutes`: the counter's state commutes under every pair of requests, and the plan still sees `(1,0)`. Reading "commutes" as the bag law on the state (the crate's `Square.Laws.Commutes`) would admit it.
4. **`LogOrder = Provides<RepeatsMatter, ConsistentOrder, ..>` is false as "the same order on every run".** `Race.Example.recorded-not-consistent`: two schedules, two logs. What holds is `Race.Loop.live-is-replay`: one log, one answer. Element I believe correct: a live recorded stream gives the bag corner ⟪noRetries, any⟫; only a replay of a fixed log gives the list corner. The need of race logic ("the order things happened") is not an element of the lattice. This is the formal failing case for the ports report's wall 2 and its proposed `ArrivalOrder`.
5. **`Ordered`'s contract `Needs<Idempotent, AnyOrder, ..>` is false if `AnyOrder` means any permutation of the arrival list, once there is feedback.** `Spine.PermutedFeedback`. The true statement is prefix-of-FIFO for every schedule (a2) plus equality on complete ones without feedback (a1). With feedback the stream is not a list that exists before the run, so the clause can only mean "any causal order"; that reading is stated, not proved.
6. **`Strict` for a racing plan is stronger than the fold needs in the idempotence clause.** `Spine.first-idempotent`, `Spine.first-sound-stutter`: the exact corner of `first` is ⟪mayRepeat, cons⟫ (the crate's `InOrder`). Harmless; too strong, not unsound. For the plan itself (where `Cx::file` drops any repeat) this is argued, not modelled.
7. **`EndsOrStalls` for logic that keeps asking** (already withdrawn in effects-design.md) is confirmed wrong: `Spine.KeepsAsking.echo-endless`. `AnyEnding` is the element.
8. **Exit clause after cancellation.** `Arrivals` claims `CanExitEarly` (truncatable and whole). Once the loop cancels, what the consumer sees is a part: `prefixG` (`SoFar`), which `MustFinish` consumers refuse (`Cancel.cancelled-refused-by-must-finish`). Without cancellation I found no unsoundness of `CanExitEarly` in this model; I did not model an early `Break`.
9. **`replay`'s divergence check compares numbers only.** [read; not modelled] `replay` (lib.rs 788 to 806) removes `seq` from the asked set and ignores the request; changed logic that asks a different request under the same number is not detected.
10. **A lost orphan blocks later commands.** [read; argued] `Cx::release` holds a command while `flying` is non-empty, and `flying` includes requests started with `spawn!` and never waited for. A race loser whose answer never comes therefore stalls every later command of that plan. Cancellation would remove this; until then it is a stall the notes do not list.

Nothing in the model contradicts these claims of the notes: order-needing logic gets one answer through the adapter (a1 to a3); answers delivered twice are given once; a lost answer gives the exact prefix; `each!` and independent asks are schedule-independent given the query claim (b); commands reach the world in program order (c1); the mislabelled-command test (c2).

## 9. Low-hanging fruit, ranked by payoff per effort

1. **Rust tests for the three refutations** (minutes each): `Cached` over `Peek, Next, Peek`; an orphaned counting query before a reporting command; a `first!` plan under two seeds. One line: "the counterexamples of `Tuners.Stateful`, `Cancel.QueryNotEnough`, `Race.Example` fail today".
2. **Make `query` mean read-only**, or add a third tag. One line: "a read-only request commutes with everything it is tagged against and may be cancelled" (`Cancel.World.readonly⇒commute`, `Cancel.World.orphan-readonly` are already proved).
3. **Gate `Cached` on the tag.** One line: "between two commands, a cache of read-only requests is invisible" (needs a proof with state; the stateless half is `Tuners.Cached.cached-invisible`).
4. **Split the order clause**: `AskingOrder` (what `Ordered` gives) and `ArrivalOrder` (what only a log gives). One line: "`Ordered` gives the list corner on every run; `Recorded` gives it per log" (both halves proved here; the lattice change is Rust work).
5. **A contract for the request stream.** One line: "the world Needs bag of queries, list of commands; the plan context Provides exactly that" (the theorem is `Plans.Core.Sound.plan-is-seq`; the type-level statement is new).
6. **Liveness with feedback.** One line: "under a schedule that eventually answers every asked request after it was asked, the adapter gives the whole FIFO run". The invariant is `Covered`, made dynamic.
7. **`Keyed` as one `Ordered` per key.** One line: "what `Keyed` delivers agrees per key across schedules" (`Keyed.PerKey` from the crate plus a1).
8. **The window bound.** One line: "after every arrival at most `window` slots are in flight". Arithmetic only.
9. **Compare requests in `replay`.** One line: "a replay that returns `Ok` asked the logged requests".

## 10. What I did not get to

* (j) The feedback finiteness table `Image<R, F ∪ {Endless}>`: not attempted; neither proved nor a counterexample sought.
* The window bound; liveness with feedback; `Break`; the `stopped` flag.
* That a slot found by offset from `head` (Rust) is the slot found by its number (model).
* `Keyed`, `Wiring`, `Port`, `Solo`, routing; several plan instances (`Plans`); `spawn!` handles; `first!` as a form inside the group model (it is modelled as a machine in `Race`); `call!`.
* Divergence detection in `replay`; repeats in a recorded log.
* `Cached`: one I/O per distinct request; joining a request already running.
* `Capped` as a bin with a queue (it is modelled as a gate on the schedule).
* Deriving "the raw bin's arrivals are a rearrangement of the reference" from the loop model of `Race`.
* The `Per` clause in `Spine.typing-sound`; any semantics for finiteness beyond
  `Spine.KeepsAsking.echo-endless`.
* Completeness of `Defun.Comparable` (decidable equality, not only a sound test).
* The Rust code was read, not run; no Rust test was added.
* PRIOR-WORK.md (another agent's survey) was skimmed for section 5 only; its citations are repeated above as "recall" and were not opened.

## Files

`agda/`: `Base.agda` (shared definitions), `Ordered.agda`, `Spine.agda`, `Plans.agda`,
`Race.agda`, `Tuners.agda`, `Cancel.agda`, `Poly.agda`, `Defun.agda`, `check.sh`. They import
the crate's `agda/{Prelude,Square,Lattice,Behaviour,Meet,Keyed}.agda`.
