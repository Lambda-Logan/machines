# A spreadsheet engine on ztd: what it was like

A headless spreadsheet engine built on affine-cat / ztd (snapshot b75f54d) with the
recommended lints, then tested part by part, against an oracle, and by an adversarial agent.
Code: `sheet/` (3,267 lines of library, 1,612 of tests). Log written as I went:
`sheet/PAIN.md` (12 entries). Marks: **[ran]** executed, **[read]** read in the source,
**[argued]** reasoning only.

**Verdict.** It works, and the library helped where it claims to: every contract mismatch
it could see, it refused, with a message that named the fix. The bugs that mattered were all
in claims the library takes on trust (a stream that "ends", a state that "ignores order"),
exactly where HAZARDS.md says they would be. They were found by an oracle and an adversary,
not by the types. The design wins came from naming the algebra: a cycle as bottom, an
aggregate as a product of monoids, collaboration as a semilattice, laziness as demand on the
same scheduler.

## What was built

| part | what it does | built as |
|---|---|---|
| `addr` | `A1`, `$B$7`, areas, row-major order | a parse state (`try_fold`), `unfold_ending` for column letters |
| `lex`, `parse` | formula text to a tree; nesting capped at 100 | tokenizer `unfold_ending`; shunting-yard as a `MutatedBy<Token>` state |
| `expr` | the tree; print with minimal parentheses; shift for fill | `#[derive(Recursive)]`, two `FoldAlg` algebras |
| `eval` | ~50 functions; lazy `IF`/`IFERROR`/`CHOOSE`; dynamic references `INDIRECT`/`INDEX`/`OFFSET`; `NOW`/`RAND`; `WEBSERVICE` as an effect | a `Recursor` walk; every aggregate is one product-of-monoids state `Agg` |
| `engine` | cells, reader indices, Excel's restarting scheduler with "wait on this cell" hints, cycles (bottom, or iterated), early cutoff, pruned dirtying | the run is `unfold_ending` over the scheduler, folded into a `Report` |
| `book` | the workbook as a machine: edit, fill, undo/redo, ticks, fetch answers, collaborators' ops; save/load | `BlackboxMachine<Event>` yielding effects; per-cell last-writer-wins register (`Contract = Any`) |
| `lazy` | computes only what is on screen | the same scheduler seeded with the visible dirty cells; `view(area)` is its only read |

## Tests: 70 passing, both lints clean [ran]

- Unit tests per part (addresses, lexer, parser round-trips and refusals, values, stack).
- Engine: chains in both directions, learned order, dynamic dependencies, cycles, iteration,
  volatile cells, fetches, ~35 functions against expected values.
- Workbook: undo/redo/fill; undo skips a collaborator's later write; save/load round trip;
  three sites converge over 59 shuffled, duplicated deliveries; the merge's semilattice law
  fed by hand (HAZARDS seam 3); a whole session through the handler-loop crate, identical
  under 50 arrival orders and replayed exactly from each log.
- **Differential**: a plain-std recursive oracle vs the engine reaching the same final sheet
  five ways (at once; backwards with a recalc per write; through garbage with recalcs at
  random points; via undo; lazily with random partial views). 900 random sheets (596 with
  cycles) x 5 paths: 0 mismatches.
- Lazy: off-screen cells, fetches and dice never evaluated; early cutoff counts.
- Two `compile_fail` refusals, each checked to fail for the stated reason.
- The adversary's 28 attack tests, kept as regression tests (below).

## The adversary [ran]

An agent attacked a copy of the engine, then the current code, aiming first at deadlock. All
20 findings reproduced on my code; 18 are fixed, 2 explained.

| finding | cause | fix |
|---|---|---|
| **hang**: iteration on a figure-eight never returns | iterated only the cycle first found, aborted for an outside cell that needed the cycle back: livelock; and out-of-fuel emitted `GaveUp` for ever | the iterated set is closed under "a member needs it" (only grows, so it ends); the stream ends after `GaveUp` |
| readers of an iterated cycle left stale | sweeps wrote in place, so early cutoff saw no change | compare with the value from before iteration |
| equal stamps decided by arrival order | strict `>` on stamps | register ordered by (stamp, text): a total order, so a true max |
| reload reuses stamps; late old op wins | stamps and clock not saved | saved and restored |
| clock overflow panics | `+= 1` on `u64::MAX` | saturating |
| undo undoes a collaborator's identical later write | undo compared text | undo while nobody wrote since this site's own last write per cell |
| fill/print loses digits; 1e300 as 301 digits | formulas printed with the 15-digit display form | shortest round-trip text, exponent when large |
| iteration memory grows with `max`; `epsilon = 0` never settles | every sweep kept; `>=` | last sweep only; `<=`; `max` capped at 32,767 |
| 16 MB texts by doubling | no cap | 32,767 characters (Excel's) |
| one edit under 4,000 running totals: 1.3 s marking | every changed cell scanned every area | areas indexed by column: 2 ms |
| cycle mode lost on save; `=#CIRC!` writable | | saved; literal refused (bottom is not a value) |
| open: running totals sum quadratically | each `SUM` re-reads its range | not built (below) |
| open: a fill whose references grow past 8,192 characters gives `#PARSE!` | Excel's length limit | by design |

What held under attack: order independence with cycles as bottom (3,000 sheets, 3 orders
each), lazy views against fresh recalculation (1,500 trials), parser fuzz (200,000 strings),
save/load escaping (20,000 texts), 98-deep formulas on a 2 MiB stack.

The lesson for the library: both of my termination claims (`unfold_ending`'s reasoning
strings) were wrong in the cyclic iteration path, and the fuel bound meant to make a false
claim harmless was itself a hang. The library took "this ends" on trust, as it says it does.
A claim's reasoning string is where to aim the adversary.

## The experience

### Joys
1. **The compiler asked the right question at the right time.** The best design decision in
   the engine came from the oracle, but I only went looking because every state had to say
   whether order matters to it. "Does order matter for cycles?" turned out to be yes, and the
   fix was algebra (below).
2. **The scheduler was a stream.** Writing recalculation as `unfold_ending` over the
   scheduler, folded into a `Report`, gave a counted, testable trace for free, and a place
   for a fuel bound (which, until the adversary found it, itself hung: fixed).
3. **Demand-driven by accident.** Because a formula says "wait on B3" rather than
   recursing, the lazy engine was a twenty-line change: seed the same scheduler with the
   visible cells.
4. **The workbook dropped straight into the handler loop** from the earlier session: an
   order-needing machine, refused raced arrivals at compile time, admitted with a log, and
   replayed exactly.
5. **Collaboration is a semilattice and the contract says so** (`Contract = Any`), with the
   law tested exactly where HAZARDS says to.
6. **Tree folds just worked.** `#[derive(Recursive)]` and two algebras compiled first time.

### Pains (ranked)
1. **Writing your own stack.** A `Vec` you push yourself is `ByHand` and has no `last` or
   `len`; I wrote a cons list. Right in principle, surprising in practice; the docs do not
   say what to do.
2. **Evaluating with a context.** Closures are `Fn`, so "evaluate each argument, recording
   reads" became a fold state (`Each`). Better code in the end, but a stop every time.
3. **Container API gaps:** no `get_mut` on `BTreeMap`; `push` vs `eat`; `BTreeSet<T>:
   Default` requiring `T: Default` (looks like a library bug).
4. **The library cannot see the claims that mattered.** Every real bug (order-dependent
   cycles, stale reads in the waiting chain, the iteration hang, the collaboration merge)
   was in what I claimed, which is exactly what HAZARDS says the compiler takes on trust.
   The oracle and the adversary found them, not the types.
5. **std interop is a crossing per boundary** (a newtype to hand effects to a std-style
   crate), and integration tests need `::sheet::` under `no_implicit_prelude`.
6. **The README's lint probe proves the wrong thing** (E0034 before clippy runs).

## Algebra that did the work

| problem | algebra | effect |
|---|---|---|
| order-dependent `#CIRC!` | a cycle is bottom in a flat domain; formulas strict in it, so monotone, so a unique least fixpoint | 51 mismatched runs -> 0 (with one bug fix) |
| every aggregate | one product of monoids (`Agg`), one pass | `SUM`, `AVERAGE`, `MIN`, `MAX`, `PRODUCT`, `COUNT`, `COUNTA` read one fold |
| collaboration | last-writer-wins per cell = max by ((Lamport, site), text), a total order, so a semilattice | any delivery order, duplicates, equal stamps, converges |
| reader indices | set union / difference (`Contract = Any`) | law tested by hand |
| scheduling | a stream of events folded into a report | testable trace, fuel bound |
| laziness | demand = seeding the same scheduler; early cutoff = equality | only the visible computed |

## Performance [ran; release; one thread; two cores, nothing else running; one run each]

| case | cells | time | per cell |
|---|---|---|---|
| chain, 100k, recompute after an edit | 100,000 | 142 ms | 1.4 µs |
| fan-out, 100k, after an edit | 100,000 | 128 ms | 1.3 µs |
| chain written backwards, first run | 100,000 | 275 ms | 2.7 µs (99,999 waits) |
| running totals, 8,000 rows, after an edit | 8,000 | 1.06 s | 133 µs (quadratic) |
| **lazy**, 100k chain, 50 rows visible: first view | 50 | 0.11 ms | |
| lazy: view after an on-screen edit | 50 | 0.06 ms | |
| lazy: view after an off-screen edit | 0 | 0.003 ms | |
| lazy: scroll to the bottom | 99,950 | 254 ms | |

- The hand loop for the same arithmetic is about 0.7 ns per cell: not a fair baseline (no
  engine), but it bounds the overhead: dependency tracking, B-tree maps, dynamic reads.
- Early cutoff costs about 0.5 µs per cell when every value really changes (0.8 -> 1.3 µs);
  it pays only where changes stop propagating. Two cheap lawful fixes earlier (skip
  reindexing unchanged reads; read an area once) took 1.3 -> 0.8 µs.
- Laziness is the large win: what is computed is bounded by what is visible.

## The ultra-lazy design

`LazySheet` (src/lazy.rs, 60 lines) computes only what is on screen, **by construction**:
its only read is `view(area)`, and a view seeds the engine's scheduler with the visible dirty
cells only. Each visible formula that reads a dirty cell waits on it, so exactly its dynamic
dependencies are pulled in; nothing else is evaluated, and no off-screen `WEBSERVICE` or
`RAND` ever runs (tested). It needs two pieces, both now shared with the eager engine:

- **Early cutoff.** Per-cell revisions. A dirty cell is first verified: its last reads are
  walked in the order they were made, waiting on the first that is still dirty and stopping
  at the first that changed; if none changed it is confirmed without evaluation. The order
  matters: walking a set would wait on a stale `IF` branch and report a cycle that is not
  there.
- **Pruned dirtying** (Adapton): marking stops at an already-dirty cell, so repeated
  off-screen edits cost O(1).

It matches the oracle on all 900 random sheets with random partial views between writes,
and the adversary's 1,500 trials against fresh recalculation.

## Not done
- The running-total fix: a tree of partial sums per column (a monoid-annotated tree), which
  needs `SUM` to be associative. Float `+` is not; an exact float sum (Shewchuk's) would
  make it so, and correctly rounded besides.
- Iteration mode is reproducible but not order-independent (Gauss-Seidel), as in Excel.
- Number formats, dates, more than one sheet, real time zones. No Agda.
