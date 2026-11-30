<!-- Moved out of src/lib.rs: this is a record of design decisions, not a
reference for using the library. -->

# The grid — shapes × drivers
One shape recurs whichever end drives the stream; the crate is that grid, filled where a
use exists, with the reason stated where empty. Columns: pulled (a [`machines::Machine`]
over an [`iter::Iterator`]) and pushed (a [`push_based::Faucet`] into a
[`push_based::Sink`]). The machines are the same in both: pushing into a machine put in
front of a sink is pulling through it[^p1].

| shape | pulled | pushed |
|---|---|---|
| source | `from_std`, `from_unseen`, `declare`, `unfold`, `forever`; `std_iters`; `collections`; mtd's `sync::mpsc` | every iterator; a faucet of one's own (a walk that reads the sink's heartbeat) |
| map | `Map` (a closure is a machine), `Values`, `Filter`, `Each` (a fold per item) | the same machines, in front of a sink |
| step with memory | `Mealy`, `Enumerate`, `FirstSeen`, `PerKey` | a [`machines::BlackboxMachine`] |
| compose | `then` | `then`, started (`start_at`) |
| product (fanout) | `Pair` (comonoid-gated; yields `These`); a gap is a shift, not a zip[^p2] | `Pair`, started |
| choice (fanin) | `EachSide`, `EachKey` | the same |
| failure | `until_err` (stop at the first; a machine or a stream), `errors_into` (collect them), `try_fold` | `try_folding(state)` |
| eliminators | `fold_wrapped`, `fold` (a machine's), `items.fold(state)`, `collect`, `Through::end`; `scan::Running` reads at every step | `pump_into`, `ended`, `finish` |
| zip (two producers) | `zip`, `merge`, `merge_sorted`, `join`, and any `Tee` | **walled**: pairing two pushed streams suspends a producer |

Cells left empty, each with its reason, so the refusals are argued with rather than
re-proposed:
* **pushed→pulled bridge** (drive a faucet as an `Iterator`): requires suspending the
  producer — the zip wall itself. The cheap direction (every iterator is a faucet) is
  shipped; the expensive one is the wall.
* **raw comonadic `duplicate` on machines**: a state copy at every step, an
  allocation the signature would not admit to. The useful part is [`scan::Running`],
  which asks for `State: Wysiwyg + Clone` and says so; the full map is `MooreComonad.agda`,
  where duplication costs nothing.
* **`premap` on a state**: subsumed. Sources carry `map`, and a map before a machine
  is [`machines::Map`] followed by [`machines::Compose::then`].
* **a reified applicative `Fold` struct**: its combine is already the pair state
  `(A, B)`, folded in one pass (`items.fold((a, b))`; `finish-split` in
  `FinishPair.agda`), or [`machines::Pair`] for machines; a struct would add ergonomics,
  not power.

