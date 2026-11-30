# Two ports onto the effects design: a checkout, and logic about the race

Follows `effects-design.md`. Both ports are on `effects-proto`; the crate itself is unchanged
(b75f54d). Marks: **[ran]** executed, **[argued]** reasoning only.

* **Checkout** (`examples/checkout.rs`): hold stock, charge, ship, email; undo in reverse
  on failure; retries; a charge that timed out is resolved by asking its status. Written
  twice, as keyed machines and as an `async fn` on tokio with a paused clock, both against
  one mock shop that keeps a ledger.
* **Best quote before a deadline** (`examples/quotes.rs`): ask five suppliers and start a
  200 ms timer; take the best price that has arrived when the timer fires.

Library additions the ports needed:

* `Sim`: a bin on virtual time, where a seed fixes every latency.
* `Keyed`: order within a key only.
* `Recorded` and `replay`: the logged route, for race logic.
* `Solo`: an app of one machine.
* A borrowed world is now a world.

20 tests, 3 doctests (2 `compile_fail`, error codes checked), clippy clean.

## What ran

| test | result |
|---|---|
| One order under every fault plan: 6 faults (ok; down, slow or rejected on the first try; down or slow on every try) on each of 7 steps = 279,936 plans | books kept in every plan; all 11 outcomes reached; machines and `async fn` agree on every outcome and ledger **[ran]** |
| 40 orders, random persistent faults, 100 random schedules | books kept; same outcomes as the `async fn` **[ran]** |
| A lost answer (order 3's charge never answered) | order 3 ends `Stuck(ChargeUnknown)`; the other four ship **[ran]** |
| Stop a checkout before any step, keep only its `Step`, resume | same end every time **[ran]** |
| The policy as a table, with no world | three transitions asserted directly **[ran]** |
| Quotes, recorded, 500 seeds | best price before 200 ms; decided at 200 ms, not at the slowest **[ran]** |
| Quotes, replayed from the log | same answer with no world; logic changed since the recording is detected **[ran]** |
| Quotes, put in asking order instead | compiles; ignores the deadline (timer asked last) or never takes a quote (timer first) **[ran]** |

## Where the design is good

1. **The policy is a pure table.** `next(order, step, answer) -> (step, request)` is the
   whole checkout. A transition is tested in one line, with no world, runtime or mock, and
   reads like a line of the spec.
2. **The continuation is data.** `Step` is `Clone + Debug`, so a checkout can be stopped
   anywhere and resumed from a copy. Add serde and it survives a crash: durable workflows,
   without a workflow engine. An `async fn`'s suspended future cannot be copied or stored.
3. **A stall says what it owes.** When an answer never comes, the run ends and each
   unfinished checkout reports where it stopped (`Stuck(ChargeUnknown)`). The `async fn`
   version waits for ever, and a timeout around it loses the information about where it was.
4. **Delivery follows the algebra.**
   * `Keyed` admits only logic that needs order within a key, and `Raced` only logic that
     needs none.
   * The checkout needs `Per<AnyOrder, ConsistentOrder>` and gets exactly that.
   * A `Strict` machine under `Keyed` is refused (`compile_fail,E0277`).
5. **Race logic is a first-class route.** Recorded, it stops at the deadline: the machine
   breaks and the loop returns. Replayed, it needs no world, and a replay with changed logic
   says where it diverged.
6. **Size is a wash.** Policy and state: 66 lines as a machine, 59 as `async fn`. Plumbing:
   57 lines (keyed machine and runner) and 55 (async trait, latency, `join_all`).

## Where the design costs

1. **An impossible arm in every machine.** `(step, got) => unreachable!()` ends the table.
   The answer enum belongs to the whole protocol, and a step's type cannot name the
   question it asked. After an `.await`, the answer has exactly its own type.
2. **Locals become fields.** The fix to the bug below needed an `unsure` flag carried
   through two step variants and six arms. In the `async fn`, the fix was a `bool` returned
   by `retry` (4 lines). Explicit state makes the flag visible, and makes every addition to
   it an edit across the table.
3. **The happy path is scattered.** The `async fn` reads top to bottom with early returns
   for failures. The machine is 23 arms, and the order of steps has to be read out of them.
   For this five-step flow, the `async fn` is easier to read and the machine easier to test
   and inspect.
4. **Turbofish and wrappers.** The runner needed `ended::<_, (Seq, Got)>` and
   `solo::<_, Ev, _>`, and every machine needed an `Ev { Begin, Got }` enum plus a `From`.
   Both are fixable in the library, not in user code.
5. **One machine for many keys cannot `Break` per key**, since a `Break` stops every key. A
   finished checkout just asks for nothing more.
6. **The async side had costs too.**
   * The protocol's trait is synchronous, so the async trait is written again (7 methods,
     plus a macro to add latency).
   * tokio has no `join_all` for borrowed futures, so I wrote one with `poll_fn`.
   * `async fn` in a public trait warns about `Send`.

## Hard walls

1. **No GADTs** (Rust). A state machine over one answer enum is partial. The options are an
   `unreachable!` arm, a protocol per machine, or direct style (`async fn`). Generated
   `expect_*` projections would shorten the arms but not remove the partiality **[argued]**.
2. **`ConsistentOrder` cannot tell asking order from arrival order** (the crate). The
   in-order adapter gives the order the logic asked in; a race gives the order things
   happened. Both are "the same order on every run", so `Ordered` admits race logic and
   silently changes what it means: the deadline is ignored, or no quote is ever taken.
   * **The fix [argued]:** a second order value, say `ArrivalOrder`, that only a log
     provides and only race logic needs. `Ordered` would then provide `AskingOrder`.
   * **Link:** this is the `into_channel` report's question 1 ("same order on every run, or
     a function of the recorded history?"), now with a failing case.
3. **An effect can happen while its answer says it failed** (the domain, in any style).
   * **The bug, in both versions:** the random 40-order test found it. A hold or a shipment
     that timed out on every try had in fact happened: the hold stayed open, or the policy
     refunded goods that had shipped.
   * **The fix:** compensate on every failure after a timeout (release by order key); a
     shipment that may have left is `Stuck`, never refunded.
   * **What found it:** the test harness, not the style. Neither design prevents this
     class; idempotency keys and status queries are the tools.
4. **No cancellation.** When race logic stops, its outstanding requests are abandoned, and
   nothing tells the world. Fixable: `SinBin::cancel(seq)`, called by the loop for each
   outstanding request when the logic stops **[argued]**.

## Better developer experience, in order of payoff [argued]

1. **`asking(machine)`**: one constructor that picks `Raced`, `Keyed` or `Ordered` from the
   machine's order clause, and refuses race logic until wall 2 is fixed.
2. **`protocol!` generates more:** an async world trait and a mock recorder next to the sync
   one, and per-variant `timed_out` answers when answers are `Result`.
3. **Typed start inputs** (`begin: B`), so no `Ev` wrapper; and `Effects` inferring its
   answer type, so no turbofish.
4. **`SinBin::cancel`**, and a loop that cancels on `Break`.
5. **`derive(Serialize)` on steps**, plus a persisted `Recorded` log: crash recovery for
   free.

## Verdict

The machine form pays off where its data-ness matters: exhaustive testing without a
runtime, resumable state, and knowing what a stall owes. It loses on reading a long flow,
and on the one thing Rust cannot type, an answer whose type depends on the question.

A plausible split: write long flows as data-shaped steps (as here), but generate the table
from a direct-style description. That is what `async fn` does, without letting the state out.
Worth trying next: a macro that turns a straight-line `step!` block into the `Step` enum
and `next`.
