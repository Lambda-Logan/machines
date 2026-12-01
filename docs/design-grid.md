<!-- Moved out of src/lib.rs: this is a record of design decisions, not a
reference for using the library. -->

# The grid — shapes × drivers
One shape recurs whichever end drives the stream; the crate is that grid, filled where a
use exists, with the reason stated where empty. Columns: pulled (a
[`machines::Machine`][Machine] over an [`iter::Iterator`][Iterator]) and pushed (a
[`push_based::Faucet`][push_based_Faucet] into a [`push_based::Sink`][push_based_Sink]).
The machines are the same in both: pushing into a machine put in front of a sink is
pulling through it[^p1].

| shape | pulled | pushed |
|---|---|---|
| source | `from_std`, `from_unseen`, `declare`, `unfold`, `forever`; `std_iters`; `collections`; mtd's `sync::mpsc` | every iterator; a `Faucet` of one's own (a walk that reads the sink's reply to each push) |
| map | `Map` (a closure is a machine), `Values`, `Filter`, `Each` (a fold per item) | the same machines, in front of a sink |
| step with memory | `Mealy`, `Enumerate`, `FirstSeen`, `PerKey` | a [`machines::BlackboxMachine`][BlackboxMachine] |
| compose | `then` | `then`, started (`start_at`) |
| product (fanout) | `Pair` (comonoid-gated; yields `These`); a gap is a shift, not a zip[^p2] | `Pair`, started |
| choice (fanin) | `EachSide`, `EachKey` | the same |
| failure | `until_err` (stop at the first; a machine or a stream), `errors_into` (collect them), `try_fold` | `try_folding(state)` |
| eliminators | `fold_wrapped`, `fold` (a machine's), `items.fold(state)`, `collect`, `Through::end`; `scan::Running` reads at every step | `pump_into`, `ended`, `finish` |
| zip (two producers) | `zip`, `merge`, `merge_sorted`, `join`, and any `Tee` | at the limit: a pair of two pushed streams suspends a producer |

Cells left empty, each with its reason, so the refusals are argued with rather than
re-proposed:
* **pushed→pulled bridge** (drive a `Faucet` as an `Iterator`): it requires a suspended
  producer, which is the zip limit itself. The cheap direction (every iterator is a
  `Faucet`) is shipped. The expensive one is the limit.
* **raw comonadic `duplicate` on machines**: it copies the state at every step. That is an
  allocation that the signature does not show. The useful part is [`scan::Running`][Running], which
  requires `State: Wysiwyg + Clone` and declares it. The full map is `MooreComonad.agda`,
  where a duplicate costs nothing.
* **`premap` on a state**: subsumed. Sources carry `map`, and a map before a machine
  is [`machines::Map`][Map] followed by [`machines::Compose::then`][then].
* **a reified applicative `Fold` struct**: its combine is already the pair state `(A, B)`.
  A fold reads that pair in one pass (`items.fold((a, b))`; `FinishPair.finish-split`).
  For machines, the combine is [`machines::Pair`][Pair]. A struct adds ergonomics, not power.

[^p1]: Proved in `agda/` for machines that do not stop (`PushFeed.Transducer.through-is-pull`);
    tested for ones that do.
[^p2]: Proved in `agda/`: a delay register and a product give the gap pair in one pass
    (`GapClock.gap-pair`).

[Machine]: https://docs.rs/machines/latest/machines/machines/trait.Machine.html
[Iterator]: https://docs.rs/machines/latest/machines/iter/trait.Iterator.html
[push_based_Faucet]: https://docs.rs/machines/latest/machines/push_based/trait.Faucet.html
[push_based_Sink]: https://docs.rs/machines/latest/machines/push_based/trait.Sink.html
[BlackboxMachine]: https://docs.rs/machines/latest/machines/machines/trait.BlackboxMachine.html
[Running]: https://docs.rs/machines/latest/machines/scan/struct.Running.html
[Map]: https://docs.rs/machines/latest/machines/machines/struct.Map.html
[then]: https://docs.rs/machines/latest/machines/machines/trait.Compose.html#method.then
[Pair]: https://docs.rs/machines/latest/machines/machines/struct.Pair.html
