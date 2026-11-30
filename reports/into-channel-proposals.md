# `into_channel`: four proposals, the handler loop, what is open

Snapshot b75f54d. Four agents each researched one direction and built a prototype against the
crate. Every prototype's tests were re-run by the coordinator; the performance table is one
common harness run by the coordinator. The handler loop is a fifth prototype, built and run by
the coordinator. Marks: **[ran]** executed, **[read]** source fetched and
read, **[argued]** reasoning only, **[recall]** memory, not a source.

The idea under study: `machine.into_channel() -> (sink, source)`, the sink `Clone` (fan-in),
both ends speaking `Awaitable<Input, Output> = Ready(Output) | NotYet { your_input: Input }`,
round robin over the cloned senders, deterministic on one thread, sinks able to reject, no
backpressure machinery, and fast.

## Recommendation

Ship four layers, each paying only for what it asks for. The boundary with the outside world
needs no channel at all; `into_channel` is for fan-in and feedback between machines inside.

| layer | what it is | cost vs direct [ran] | determinism |
|---|---|---|---|
| handler loop | the impure side as a `Faucet` that reads the logic's heartbeat; no channel, buffer or cell | a hand loop, within 0.6 ns | a function of the arrival log |
| `feedback(machine, ext, wire)` | a loop wired at compile time; the delay is a plain field | 0.94x a hand loop | a function of its input |
| owned `Line` | machine, state and output queue by value; no cell | ~7x a vectorised fold, ~1.8x a bare `VecDeque` | Kahn (one history) |
| shared channel | `Rc<RefCell>`, `Clone` senders, a rotation policy as a type parameter | ~16-23x a vectorised fold | by policy, below |

Policy for the shared channel:

| policy | cross-sender order | determinism | price |
|---|---|---|---|
| arrival (eager: `send` steps the machine) | `AnyOrder` | reproducible; answers schedule-independent by contract | none beyond the cell |
| first arrival (lazy, skip an empty sender) | `AnyOrder` | the same | input queues; a scan over senders per pull |
| in turn (lazy, wait for the sender whose turn it is) | keeps the senders' order | Kahn | a silent sender stalls everyone; unbounded queues or artificial deadlock |

Coordinator's judgment **[argued]**: first-arrival round robin is dominated. It gives the same
guarantee as eager arrival order (reproducible, order-blind consumers only) and pays for input
queues and a scan to do it. What it adds is fairness when sends are batched before pulls, which
an order-blind consumer can only observe by exiting early. If multiple writers into an
order-needing machine matter, in-turn is the policy that earns its cost; otherwise eager.
In-turn is for internal senders that are sure to produce: at the outside boundary a silent
peer would stall everyone.

## The handler loop (the route to async)

The loop: pull what the business logic asks for, start those effects on the impure side,
push what has arrived, repeat. Out-of-order arrival is a fact of the outside world, so the
aim is replay, not a fixed order.

* **It is the crate's `Faucet` with a heartbeat.** The logic is a `BlackboxMachine` whose
  `Yields` are the effects to start (`Option`, an array, a `Vec`). The impure side is a faucet
  for that heartbeat: `Sink::consume` hands the requests back by value, the faucet starts them
  and waits for the next arrival. It ends when nothing is outstanding or the logic stops
  **[ran]**. No rejection arises: there is no buffer to fill.
* **The handler is the only sender**, so the logic sees one ordered history, and there are no
  batch boundaries to observe. The replay log is the sequence of arrivals given to the logic.
* **Nothing happens without an arrival.** Time is an arrival: a timer is an effect, and its
  firing is logged like any result **[ran, with real threads and a real timer]**.
* **The contract decides whether a log is needed.**
  * Order-blind logic (a crawler: which pages exist) read arrivals in raced order
    (`AnyOrder`, the mpsc wrapper's `Arrivals`) and gave 1 answer over 500 distinct arrival
    orders **[ran]**. It needs no log.
  * Order-needing logic (first quote wins, with a timeout) is refused raced arrivals at
    compile time. Recorded, it gave 10 distinct answers over 202 schedules, and every one
    replayed to the same footnote and the same requests **[ran]**.
  * Expected by the same reasoning, not built: `AnyOrder` + `RepeatsMatter` needs
    deduplication but no order; `AnyOrder` + `Idempotent` survives any at-least-once
    redelivery **[argued]**.
* **Replay detects divergence**: it compares what the logic asks for with what the recorded
  run asked for, and names the first arrival where they differ **[ran]**.
* **The recorded faucet's order is a claim**, and it stretches the clause. It provides
  `ConsistentOrder` on the reasoning "the order of this run is its log's; the run is the fold
  of its log". The crate's own error text reads `ConsistentOrder` as "an order that is the
  same on every run", which a live recorded run is not; a replay is. Either the clause means
  "a function of the recorded history", or a recorded live run needs a clause of its own.
* **It is also `nonblocking::Handler`**: starting effects is `send`, pushing an arrival is
  `receive`, and `Events.agda` proves why state is touched only in the second. Nothing in the
  crate joins the two yet **[argued]**.

Cost per arrival **[ran]** (4,000,001 arrivals, each asking for one effect run inline; median
of 11; two noisy cores):

| case | ns per arrival |
|---|---|
| hand loop: step, run the effect, step | 2.41 |
| heartbeat faucet, not recorded | 3.01 |
| heartbeat faucet, recorded | 7.94 |
| replay of the log, with the divergence check | 2.40 |

Recording costs about 5.5 ns per arrival with a flat log (arrivals, requests end to end, and
where each arrival's requests end). A log holding a `Vec` per arrival cost 56.65 ns: the
allocation, not the recording, was the cost. `Vec` yields measured the same as `Option`
yields here, which probably means the optimiser removed the allocation; not verified.

## A hint on `NotYet` (not built)

A suggestion of when to retry, not a promise **[argued throughout]**.

* **Make it a cause, not a clock**: "lane 3 has to send first", "room after 2 pulls". A cause
  replays exactly; wall-clock time exists only at the handler, where it is a logged arrival.
* **What it buys**: no scan over idle senders (a waker as data, so it can be logged);
  right-sized runs; a wait-for graph, in which a cycle is an artificial deadlock the driver
  can resolve deterministically; sleeping until the earliest hint.
* **Size [ran]**: a `u32` hint fits in existing padding (16 bytes with or without it for a
  `u64` item; 72 for a 64-byte item). A `u64` hint adds 8 bytes on the sink side.
* **The law**: ignoring the hint, or polling at any other time, gives the same answer. The
  hint should be readable by the driver and opaque to the logic, or it is a second timing
  leak.
* The streaming-systems name for a suggested time is a heuristic watermark, with "late" data
  after it **[recall]**.

## Determinism: three readings, all tested

* **(a) reproducible**: same program, same output. Holds for every policy on one thread **[ran]**.
  "Round robin first arrival is deterministic in a single non-asynchronous thread" is true in
  this sense.
* **(b) Kahn**: the merged order is a function of each sender's history alone. First arrival
  fails it: histories A = [clone B, 1, 2], B = [10, 20] give `[1,10,2,20]` under "all sends,
  then pulls" and `[1,2,10,20]` under "pull after each send"; 2000 random schedules of one
  four-sender script gave 450 distinct orders **[ran]**. In-turn with `Clone` and `Drop` as
  tokens in the sender's own queue gave one order over the same 2000 schedules **[ran]**; that
  it is Kahn in general is **[argued]** (a sequential process doing a blocking read on one lane
  at a time). Without the in-band token, a clone made mid-stream joins at a point that depends
  on consumption, and Kahn is lost **[ran]**.
* **(c) by contract**: cross-sender order is `AnyOrder`, so an order-needing consumer is a
  compile error and an order-blind one gets the same answer on every schedule **[ran]**.

Tick-based rotation (at most one item per live sender per tick) is a fourth point: order is a
function of histories plus tick boundaries; moving a boundary changes it **[ran]**.

## `Awaitable`

* It is `ControlFlow<O, I>` with a name: same layout over 13 input/output pairs **[ran]**. What
  the name can carry is a law: **a `NotYet` hands back the value given and changes nothing.**
* **Three different "no"s**; `NotYet` honestly carries only the first.
  1. Not yet (bound reached; a re-entrant send from inside the machine's own step; in tick mode,
     this sender already gave its item): `NotYet { your_input }`.
  2. Never again (the machine gave `Break`, or the source was dropped): a `Gone(t)` arm.
     `ControlFlow<Gone<T>, Awaitable<T, ()>>` and `Awaitable<T, Result<(), Gone<T>>>` are both
     16 bytes for `u64`, the same as `Awaitable<u64, ()>` **[ran]**.
  3. This item refused: lazily it cannot be known at `send`, so it is a yield at the source;
     eagerly it stops the machine and the footnote names the item.
* **The source needs a third state.** `() -> Awaitable<(), O>` cannot say "ended"; all four
  prototypes wrap it (`Option<Y>` inside, or `ControlFlow` outside). 0 extra bytes for `u64`,
  8 for a `Box` **[ran]**.
* **A rejected send is not an event, if the sender retries the same item.** With bound 1,
  22,619 rejected-then-retried sends over 2000 schedules left the merged order unchanged; and
  draining after any such schedule equals `xs.through(m)` over 300 seeds **[ran]**.
* **Rejection is a determinism leak the types do not close.** A sender that drops a rejected
  item gave `Sum(5)` or `Sum(1)` depending on whether the driver polled between sends **[ran]**.
  Only `#[must_use]` stands against it; the item's fate after `NotYet` is the caller's claim.
* **Arrows `a -> Awaitable<a, b>` do not compose freely.** When the second stage refuses, the
  composite holds a `b`, not the `a` **[ran]**. It needs a one-slot buffer, an inverse, or
  readiness asked first; on one thread `is_ready` then `send_ready` is exact. futures-rs #409
  proposed `poll_ready` so the value need not exist before the sink is known ready **[read]**.
* **The round-robin fold** is a monoid only on the source side (`I = ()`: unit `NotYet`, every
  `Ready` a left zero). It is `find` over the rotation from the count, not `fold::First`
  **[ran]**. Written as a `Find` fold it cost about 2 ns per pull over a hand loop in one
  prototype's own bench; in the common harness the two are within noise.
* Retry-until-ready is iteration of `a -> a + b`; a pure refusal returns the same input for
  ever **[ran, with fuel]**. The name "Elgot iteration" for this is **[recall]**.

## Contracts

* **Source** = `M::YieldContract::Provides<mix of the senders>`. The mix is `Merged` then
  `Rekeyed` for arrival and first arrival, which equals the mpsc wrapper's `Arrivals`
  **[ran]**; `Interleaved` for in-turn and tick.
* **`Clone` gated at the type level, no specialization**: a mode or policy as a phantom
  parameter, the bound on `share()` or on construction. An order-needing machine is refused
  with the crate's own "needs `ConsistentOrder`; the stream gives `AnyOrder`" **[ran]**.
* **Finiteness.** The source is {ends, stalls}: it ends when no sender is alive and the buffer
  is empty, or the machine breaks. One `NotYet` is one "later" step, and `Stalls` is `NotYet`
  for ever. In the existing lattice, with no new atom: a polled face is `NeverStalls`, and
  dropping its `NotYet`s is `Filtering`, whose image is `AnyEnding` **[ran, type-level]**.
* **Feedback is not `Chained`.** `Chained(G, G) = G` (`Meet.chained-idem` **[read]**), so no
  iterate of chain leaves `AlwaysEnds`, yet an echo loop over one item never ends **[ran]**. It
  is a trace. For a statically wired loop, `Image<R, F ∪ {Endless}>` (read the machine as if
  its input may never end) is a sound over-approximation on the cases simulated **[ran, 2-3
  machines per class; not proved]**:

  | R \ F | Halts | Stalls | Endless |
  |---|---|---|---|
  | Keeping | {H,E} | {S,E} | {E} |
  | Taking | {H} | {H,S} | {H} |
  | Filtering | {H,S,E} | {S,E} | {S,E} |
  | Stopping | {H,S} | {H,S} | {H,S} |

  The least fixpoint of `Y = Image<R, Merged<F, Y>>` is unsound (it gives {H} for
  Keeping/Halts). `feedback_ending` is the least fixpoint licensed by a ranking-function claim
  in `lawful_reasoning`, as `unfold_ending` is. A loop closed by hand through the dynamic
  channel is invisible to the types and falls under the unseen-source convention.
* **Quiescence under feedback**: the loop holds a sink, so "every sink is gone" never fires.
  The end is an empty tick, or an uncounted feedback sender (as `WeakSender` in flume and
  async-channel **[read]**).
* **A leak already in the crate** **[read; timing-dependence argued, not run]**: the mpsc
  wrapper's `try_iter` claims `Arrivals` with `CanExitEarly`, and `mpsc.rs`'s own test folds it
  with `sum().fold_wrapped(rx.try_iter())`. Its answer depends on what had arrived. `SoFar`,
  which folds already refuse, would say so.

## The walls in the README

Moved, not opened. A run-to-completion faucet pumped into the sink buffers the whole stream,
which is `collect`. `NotYet` helps only a producer that can hold its item and return, i.e. one
that is already steppable. Pushed `zip` with two typed sinks works and is Kahn, with a backlog
as large as the leading side (100 of 100) **[ran]**.

## Poly and feedback categories

* **Read as theorems**: Moore machines are maps `Sy^S → By^A`; a wiring diagram is a map of
  polynomials (Spivak, arXiv 2005.01894, in excerpts). Mealy systems are morphisms of the free
  feedback category `St(Set)`; traced = feedback + yanking, and a non-trivial delay is what
  separates feedback categories from traced ones (Di Lavore et al., arXiv 2010.10069).
* **Declared analogy**: the crate's `Machine` is Mealy (`next_step` reads the input of the same
  step); a lane in front of it makes it Moore, and that lane is the unit delay that makes a
  loop causal. Sink and source are the update and readout halves.
* **The square**: `Ch(n ∘ m)` against `Ch(m)` wired into `Ch(n)` agrees on items and costs one
  more tick **[ran, one instance]**. Functorial into histories, lax into clocked machines.
* A sink that sometimes rejects is a map into a non-monomial polynomial (the accepted inputs
  depend on the state). Rust cannot type that, so `send` is total and returns the item.
* Kmett's `instance Costrong Mealy` is feedback through laziness (`d` defined by itself)
  **[read]**; strict Rust needs the delay register instead. His `Tee` is documented
  deterministic and `Wye` non-deterministic, and `wye` is left-biased, not fair **[read]**.

## Performance

One harness, one workload **[ran by the coordinator]**: `Map(3x+1)` over 4,194,304 `u64`,
chunks of 1024 (send each, then drain), median of 11, one thread, two noisy cores. Differences
under about 20% are noise.

| case | ns/item | vs baseline |
|---|---|---|
| baseline: `through(Map)` pumped into a state (vectorises) | 0.49 | 1.0x |
| bare `VecDeque` | 1.99 | 4.1x |
| eager `Line`, owned, no cell | 3.64 | 7.4x |
| eager shared, 1 / 4 senders | 7.93 / 7.55 | 16x / 15x |
| lazy first arrival, 1 / 4 senders (three prototypes) | 8.8-17.7 / 8.6-10.9 | 18-36x / 18-22x |
| lazy in turn, 1 / 4 senders (three prototypes) | 8.1-16.7 / 8.0-11.5 | 17-34x / 16-23x |

* Any queue costs about 4x: it defeats the fusion the baseline gets. The cell adds about as
  much again.
* Rotation policy does not decide performance when every sender is active. Idle senders do:
  first arrival scans them, about 1 ns per idle sender per pull (69-82 ns with 63 idle; 22 ns
  with 15 idle) **[agents' own benches]**. A ready-list or bitmask would fix it; not measured.
* Agents' own benches, not re-run: sending a run under one borrow recovers most of the cell's
  cost (unit yields: 2.59 → 0.77 ns); `RefCell` is about 1.5 ns over `UnsafeCell`;
  `Cell<Option<_>>` take/put is 5x worse; handing back a 64-byte item costs about 8.5 ns per
  rejection and nothing on the accepted path; `std::sync::mpsc` on one thread is 29-37 ns.
* The static `feedback` combinator matched a hand loop (1.37 vs 1.46 ns per Collatz trip); the
  dynamic channel was 4-5x that. Assembly not inspected.
* One Kahn-prototype outlier: its one-sender rows are slower than its four-sender rows in the
  common harness (15-18 vs 10-11 ns). Not investigated.

## Questions for the owner

1. Does `ConsistentOrder` mean "the same order on every run" or "a function of the recorded
   history"? Its doc and its error text read as the first. Under that reading first arrival
   may claim it, and a recorded live run may not.
2. Must both ends be literally `Awaitable<_, plain>`? The source cannot then tell the end from
   "not yet".
3. Eager or lazy? Eager has no round robin, reports "never again" and re-entrancy at `send`,
   and is the cheapest shared form. Lazy is where rotation lives.
4. Is in-turn's price (a silent sender stalls everyone; one item per turn) acceptable where
   several writers feed an order-needing machine? Are weights (StreamIt's round-robin joiner)
   needed?
5. Should the crate's convention "a stop that does not come is a stall" extend to loops?
6. Should `into_channel` take a `Machine` (and use its own `YieldContract`) or a
   `BlackboxMachine` (only `Stops`)?

## Not done

* No Agda. Suggested statements, unchecked: `drain-is-through`, `reject-no-event`,
  `strict-kahn`, `skip-not-kahn`, `first-ready-monoid`, `tick-ends`.
* Not read: Kahn 1974 and Kahn–MacQueen 1977 (scanned or blocked; the match between the in-band
  clone token and dynamic networks is **[recall]**), the Niu–Spivak book, the original
  Katis–Sabadini–Walters paper, LVars FHPC'13, nLab on Elgot monads. Lustre's causality rule is
  **[recall]**.
* House rules: the in-turn reader, the test drivers and the benches use loops.
* No keyed variant (`Per<AnyOrder, C>` with history-determined sender tags).
* The prototypes are five separate crates, not one design; nothing is merged into the library.
* Handler loop: no deduplication or at-least-once test; no check that every logged arrival
  answers a request made earlier; the log is in memory; effects still running when the logic
  stops are abandoned; no hint; `Handler` and `Events.agda` are not connected to it.

## Sources

* Kmett, `machines` (github.com/ekmett/machines, 614a257): `Type.hs`, `Wye.hs`, `Tee.hs`, `Mealy.hs`.
* futures 0.1 `AsyncSink`: https://docs.rs/futures/0.1/futures/enum.AsyncSink.html ;
  futures-rs issues #256, #409, #751.
* Edwards & Tardieu 2005: https://www.cs.columbia.edu/~sedwards/papers/edwards2005deterministic.pdf
* Tardieu & Edwards 2006: https://www.cs.columbia.edu/~sedwards/papers/tardieu2006specifying.pdf
* Abramsky, generalized Kahn principle: https://arxiv.org/pdf/1112.0427
* StreamIt CC'02: https://commit.csail.mit.edu/papers/2002/streamit-cc.pdf
* Spivak, Poly: https://ar5iv.labs.arxiv.org/html/2005.01894
* Di Lavore et al., feedback categories: https://arxiv.org/pdf/2010.10069
* Monoidal streams: https://ar5iv.labs.arxiv.org/html/2202.02061
* LVish POPL'14: https://www.cl.cam.ac.uk/~nk480/lvish-popl.pdf
* Keeping CALM: https://ar5iv.labs.arxiv.org/html/1901.01930
* Hydroflow: https://arxiv.org/pdf/2101.01159 ; DFIR operator docs (hydro.run)
* timely `Feedback`/`LoopVariable`, differential `iterate` (docs.rs)
* Rust fan-in: futures `select`/`select_all`, futures-concurrency `Merge`, tokio `StreamMap`,
  itertools `interleave`, crossbeam `select!`, std/tokio/flume/async-channel channel docs.
* Capretta, arXiv cs/0505037 and Altenkirch–Danielsson–Kraus, arXiv 1610.09254 (abstracts only).
