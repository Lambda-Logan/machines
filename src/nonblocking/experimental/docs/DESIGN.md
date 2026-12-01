# `nonblocking::experimental`: the design

Effects on machines, and `plan!`. Behind the crate's `experimental` feature, which needs std,
the `machines-plan` proc macro, and Rust 1.88 for that macro. The crate's `Contract` and its
lattice are used as they are; nothing here changes them. Marks: **[ran]** executed by the
tests named; **[argued]** reasoning only.

The one idea: effects run side by side in the world, and a machine that needs order is given
its answers in the order it asked. Everything else is what that costs once answers feed back
into the requests they cause (`MVC.md`, section 0).

## App state and the edge

- **App state: the business logic.** Machines, plans, their `State`, `Wiring` structs, and
  each plan instance's `Cx` (its ledger: what it asked, what it awaits, what was filed, what
  it let go). Plain data, copied and resumed together.
- **The edge: what the world has in hand.** Bins (`sin_bin`), tuners (`Capped`, `Cached`)
  and the loop's own flight table. A plan never reads it.

The in-flight tables on the two sides have distinct names: `Cx::awaiting` (app state) and
`Flights` (the edge).

## The pieces

| piece | what it is | side |
|---|---|---|
| `protocol!` | every effect of the app, one line: request enum, answer enum, a `World` trait with one typed method per line, each line's kind and resource | app |
| `sin_bin::{Inline, Threads}`, `Sim` | where a world runs: on this thread in a chosen order, on threads, in virtual time | edge |
| `Capped`, `Cached` | at most n running; one I/O per distinct query between commands on its resource | edge |
| `Ordered`, `Raced`, `Racing`, `Keyed` | adapters at the machine: in asking order; as they arrive; as they arrive, marked as racing; in order per key | app |
| `Wiring`, `Port` | several machines as one app, routed by one total `match` on the answer enum | app |
| `plan!`, `Plans`, `Cx` | straight-line code with waits, compiled to a state machine whose state is data; many instances as one machine | app |
| `Effects` | the loop: start what was asked, give back what arrived, until nothing is outstanding | edge |
| `map_async` | `xs.map(f)` where the world computes `f`, with a window; no feedback, no loop | both |

## Kinds and resources per protocol line

A line reads `kind[(resource)] Variant(Request) -> Answer = method;`, for example
`query Price(Price) -> u64 = price;`, `command(stdin) NextLine(NextLine) -> u32 = next_line;`,
`query(db) Load(Load) -> Option<u32> = load;`. Any other kind word is a `compile_error!`.

The three kind properties are independent (Kammar and Plotkin, POPL 2012, Fig. 7, Thm 13):
Swap (checked per pair), Discard (per operation), Copy (not per operation). A resource
refines Swap: lines on different resources commute, whatever their kinds; kinds order lines
only within one resource. A line that names none is on `Res::WORLD`, so a protocol with no
resources behaves exactly as kinds alone say.

| kind | runs side by side | let go (no one can take its answer) | cached |
|---|---|---|---|
| `query` | yes | dropped if unsent, cancelled if in flight; stops holding back commands | between commands on its resource, when shared |
| `commute` | yes | still runs; answer discarded; still holds back the next command on its resource | never |
| `command` | with nothing else on its resource; with everything on other resources | still runs; answer discarded | never; drops its resource's cache entries at its start and end |

Kinds and resources are unchecked claims. A plain value used as a request with no protocol
(an integer, `String`, `()`) is a command on `Res::WORLD`; any other type needs one `Kinded`
line. Requests from `Ordered`, `Raced`, wirings and `Racing` carry their protocol kinds.

## One loop; the order split outside the lattice

`Effects<B, Req, Got, T = ()>` is the only loop; `T` is its tape.
`Effects::new(bin, asks)` keeps nothing and admits only logic whose heartbeat is
`OrderBlind`. `Effects::recorded(bin, asks, &mut log, why)` keeps a `Log` and admits any
logic (`Recorded<'l, ..>` names it). The crate's contract cannot express "which answer came
first" (`agda/Race.agda`: `Example.recorded-not-consistent`), so the gate is the tape's
`Admits`, not a contract. Both provide
`Arrivals = Provides<RepeatsMatter, AnyOrder, AnyEnding, CanExitEarly>`. A plan's `Races`
is `Races` if it or a plan it calls uses `first!`. `replay` compares each asked request with
the logged one; `Err(i)` is the first divergence.

## Letting go of requests

One operation, `Cx::forsake(slot)`, applied by kind as in the table. Three things call it:

1. **A plan instance finishes.** Every open request is let go. Commutes and commands still
   held behind a command keep draining in program order.
2. **`first!` takes a side by value.** The rest of that side is let go once the race is
   decided. `first!(&mut a, b)` keeps `a`, as `tokio::select!` keeps a future given by `&mut`.
3. **A fold in `each!` stops.** What it has not read is let go.

Which handles are dead is the compiler's move check. The plan's shadow is compiled against a
`Handle` that is neither `Copy` nor `Clone`: waiting on a consumed side is E0382 at the
user's line, and keeping a copy is E0599. Both are doctests.

## `each!` with a fold

`let found: bool = each!(skus, |s| Stock(s), any(|b: &bool| *b));` starts every request
together and feeds the answers to a machine over answers, which may stop early; when it
stops, the rest is let go. The `let` names what the fold answers, because the fold's state is
kept, erased, in the plan's state. The fold's own contract picks the order it reads in, so
the plan stays `Blind` either way:

- **Arrival order** when the contract needs no order (`AnyOrder`) and not the whole of its
  input: `any`, `all`, a sum. This is the crate's `until_err` law: such a consumer answers
  rightly for whatever part arrived.
- **Asking order** otherwise, stopping after a prefix: `find` gives the first match in the
  order asked.

## The term and the machine

`plan!` emits each plan three times: `run` (the state machine), `__shadow` (type-checked
only), and `direct` (the body as written, each wait blocking while it pumps the world).
`direct(bin, |cx, pump| p::direct(cx, pump, args))` runs the term;
`traced(p::start(args), bin)` runs the machine. On the same deterministic bin they must agree
on the answer, every request in order, the world afterwards, and the clock. This is
`Defun.code-simulates` (`agda/Defun.agda`), checked per plan by test, not proved for the macro. It
checks the lowering, not the independence grouping, which rests on the kind and resource
claims.

## Generic plans

`fn tries<R: Retry>(r: R, n: u32, unsure: bool) -> (R::Answer, bool) in Req, Got`. The state
is `State<R>`; a call names the type, `call!(tries::<Hold>(..))`. Type parameters only: a
lifetime would put a borrow in data. In `examples/experimental_checkout.rs` one generic plan
does the retrying of five steps.

## Witnesses [ran]

`cargo test --release --features experimental --test 'experimental_*'` (the suites are
`tests/experimental_*.rs`; below, by the part after the prefix):

| claim | test |
|---|---|
| Order-needing logic with follow-up requests gives one answer whatever finishes first; the adapter is needed | `effects`: 300 schedules × windows 1, 2, 8, 64, and a hand-driven unordered run with over 100 journals |
| A cached query is not served across a command on its resource; it is kept across another resource's command | `kinds`; `resources`: 2 I/Os across a read of stdin, 3 across a save |
| Shared queries make one I/O; commutes are never merged | `kinds` |
| A finished plan's orphaned queries are cancelled; its commute and held command still run | `kinds`, also through `Cached` over `Capped` |
| A live race loser taken by value is cancelled, and the next command does not wait | `kinds` |
| A plain `Raced` machine's unwanted query is cancelled | `kinds`; `quotes`: the bare `Ordered` run ends at the slowest supplier, not at the timer |
| A pending read of an outside source holds back nothing on another resource | `resources`: 1000 ms, not 1010 |
| Reads of one source stay in the order written; on one resource a command is still a barrier | `resources`: FIFO and LIFO |
| A wrongly named resource reorders, and a timed bin shows it | `resources`: rightly named 5, wrongly named 0, even in code written one ask after another |
| `any` reads in arrival order and stops at the first match; the rest are cancelled | `folds`: 30 ms, not 70; one request reached the world |
| `find` reads in asking order | `folds`: `Some(100)` on 50 seeds; done at 990 ms |
| A search gives one answer on every schedule | `folds`: 5 sets × 200 seeds |
| The machine agrees with the direct form | every plan in `kinds`, `resources`, `folds`, `plans`; checkout on all 279,936 fault plans; the quote race (500 seeds) |
| The checkout plan = the hand-written machine = the `async fn` | `checkout`, every fault plan, ledgers included; a copy of a plan's state resumes at every step |
| Racing logic runs recorded and is refused unrecorded; order-needing logic is refused unordered | `compile_fail` doctests in the module |

## Known limits

1. **The term is not an oracle for kinds or resources.** A wrong claim reorders both forms
   the same way. A bin that reverses order, or runs effects at answer time with skewed
   latencies, is the check.
2. **No resource touches everything.** There is no `command(*)`.
3. **A fold in state is code.** The state stays `Clone` and `Debug`, but a fold's predicate is
   a closure, so a state holding a fold cannot be compared or serialized.
4. **A fold's order rests on its declared contract**, the fold author's claim.
5. **The move check covers plan code that names `Handle`.** A helper taking the runtime
   `Handle` would not type-check against the shadow. A use after `first!` consumed a side
   reports twice: at the user's line, and at the `plan!` call site.
6. **Nothing checks that a `query` reads only**, and Rust has no effect typing: a machine that
   does I/O in `step` is caught only empirically (`MVC.md`, section 5).
7. **Not built** [argued in `MVC.md`]: a scoped thread bin (`threads` leaves a cancelled
   query's thread running after the run), `direct` sharing the loop's flight table, replay as
   a bin, protocol lines answered by plans, a bin Monoid.
