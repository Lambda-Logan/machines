# Proof corpus

Forty-two files, all `--safe`, no postulates, termination and positivity
checking on. Checked against Agda 2.6.3 / stdlib 1.7.3, from this directory
(the standard library's path is passed with `-i`; Debian puts it at
`/usr/share/agda-stdlib`, and Agda needs a UTF-8 locale):

```sh
export LC_ALL=C.UTF-8
STDLIB=/usr/share/agda-stdlib
for f in FoldEnv Hylo AbsorbEnv Order Machine TwoAbsorb ScopedAbsorb GapClock FinishPair; do
  agda --safe -i "$STDLIB" -i . "$f.agda" || exit 1
done
for f in Comonoid FoldScan Summaries ExitPolicy Push Yoneda YonedaAlg Concurrent Events Outstanding \
         Square Kleisli Prelude Action Segments Meet TryFeed Cayley Updates Unit PushFeed \
         TreeFold Slots Holes Keyed Sorted FirstSeen Dfa Lattice Behaviour MayMust Couplings; do
  agda --safe --without-K -i "$STDLIB" -i . "$f.agda" || exit 1
done
agda --safe --cubical --guardedness -i "$STDLIB" -i . MooreComonad.agda
```

The formalization of `nonblocking::experimental` (nine files, `--safe --without-K`, builtins
only) is in `src/nonblocking/experimental/agda/`; it imports `Prelude`, `Square`, `Lattice`,
`Behaviour`, `Meet` and `Keyed` from here, and its `check.sh` checks it against them.

Agda takes one file per call. Cubical is confined to `MooreComonad`: its laws are
equalities between coinductive machines.

`Order` imports `AbsorbEnv`; `Events` imports `Concurrent`; `Outstanding`
imports both. `Kleisli` and `Sorted` import `Square`; `Action`, `Segments`,
`Meet`, `TryFeed`, `Cayley` and `Updates` share `Prelude`, and the last three
import `Action` and `Segments`; `Dfa` imports `Action`. `Lattice` shares `Prelude`; `Behaviour` imports `Lattice`; `MayMust` and
`Meet` import both; `Couplings` imports `Lattice` and `Square`. The rest are self-contained.

## Index: theorem → Rust artifact

| File | Theorems | What it licenses in the crate |
|---|---|---|
| `FoldEnv` | `blind`, `agreeV/R`, `balV/R`, `bananaV/R`, `collapseV/R`, `WSV`/`safeV` | The two-phase fold API: `blind` (a bottom-up algebra cannot see binders, for every algebra); `agree` pins the exponential-carrier workaround; `safeV` is well-scoped resolution. |
| `Hylo` | `absorb-sound`, `banana`, `pair-annihilates`, `pair-short`, `reflection`, `copy-and-analyze` | `FoldAlg::absorbing` short-circuit soundness; `cata::Pair`'s absorption is the conjunction; `Rebuild`'s reflection law. |
| `AbsorbEnv` | `naive-leaks`, `balG`, `brkAb`, `agree` | Why `#[recursive(scope)]` uses a Drop-guard: skipping the restore on `Break` corrupts the env; the guard restores on every exit. |
| `Order` | `order-perm`, `order-observable` | Driver-owned motion makes sibling order unobservable for every plain-fold algebra; absorption makes it observable again. |
| `Machine` | `key`, `machine≡fold` | The bracketed, depth-carrying `FoldMachine` in the `cata` tests: the scoped fold as a `machines::Machine`. |
| `TwoAbsorb` | `agreeV/R` | `try_fold2` and the either-bubble design: cross-sort bubbles need promotes acting as sections on absorbed values. |
| `ScopedAbsorb` | `balV/R`, `agreeV/R` | `try_fold_in2`: guarded scoping with cross-sort bubbles; annihilation must be env-uniform. |
| `GapClock` | `delay-reads-back`, `gap-pair` | A stream paired with a shifted copy of itself is not a zip: one clock, one pass (the zip note in `data`). |
| `MooreComonad` | `counit-l`/`counit-r`/`coassoc` (the comonad laws), `dup-tracks`, `scan-last` | The theory behind `scan::Running`: a fold read after every item is the extract-image of the duplicate orbit. The raw `duplicate` is refused in Rust (a state copy at every step); this module holds the real map. |
| `FinishPair` | `split`, `finish-split` | A fold into a pair state (`items.fold((a, b))`, `machines::Pair`): one pass into a pair, finished componentwise, equals two passes finished separately, so a finish is a plain closure with no law (`map_footnote`). |
| `Comonoid` | `del-unique`, `dup-unique`, counit, coassociativity, cocommutativity | `base::Comonoid`: the counit laws force the diagonal, so copyability is a property of a type. |
| `FoldScan` | `total-ignores-order`, `tally-sees-order` | A total (`fold::Reduce` of `Sum`) needs no retries only; a running total (`scan::Running`) needs a consistent order too. |
| `Summaries` | `saturating-ignores-order`, `checked-ignores-order`, `count-ignores-order`, `count-sees-repeat`, `max-ignores-order-and-repeats`, `first-ignores-late`, `first-sees-order`, `last-sees-order`, `last-sees-repeat` | The contracts of `fold`'s summaries, over ℕ with the crate's additions: the unsigned saturating `Sum`, the checked `Result` `Sum` and `Count` need no retries only; `Max` needs nothing; `First` and `xs.first()` (the machine `TakeFirst`, whose state is `First`) need a consistent order; `Last` needs both. |
| `ExitPolicy` | `first-prefix-exact`, `max-prefix-bound`, `last-prefix-wrong`, `exit-source`, `stays-final` | `execution::ExitPolicy`: `TakeFirst` may stop early because the first item is exact on any prefix; a fold's answer needs the whole stream (`MustFinish`), so a fold followed by a reader that stops early is refused; a run ends as its input did or as the machine's own stop says. |
| `Push` | `push-is-list`, `emits-ofList`, `lend-embeds`, `twice-is-no-lender` | A push stage in its reply-free case: a stage that ignores what its continuation returns is a Mealy machine with list output; a lending machine embeds into it, not conversely. `push_based`'s sinks read one reply, `Break`, and a faucet may read a heartbeat. |
| `Yoneda` | `yoneda`, `run-natural`, `peek-natural`, `peek-is-no-tree` | A push stage generic in its continuation's result: without replies, a stage natural in its sink is its outputs. With replies, naturality is not enough: a stage that reads a reply and keeps the old state is natural and is no program, the hazard a push design with replies must rule out (`push_based` hands the sink back by value, so a stopped sink cannot be read again). |
| `YonedaAlg` | `yoneda`, `at-of` | For any interface, a piece natural in an algebra-style sink is a finite program against it: what a push design with replies would be. |
| `Concurrent` | `together≡in-turn`, `apart⇒in-turn`, `cancel-then-retry`, `order-observable`, `retry-observable`, `idempotent-not-enough` | The deferred `Together` schedule (the commented-out plans at the end of `nonblocking`'s source): two plans whose requests are pairwise independent may run together; without that, the interleaving is observable. |
| `Events` | `expand-correct`, `events≡in-turn`, `cancel-anywhere`, `lost-update` | `nonblocking::Handler`'s two parts: events interleaved arbitrarily equal whole requests in turn when they commute; a read at `send` written back at `receive` loses an update under overlap. |
| `Square` | `sound`, `complete`, `exact`, `++-cong`, `list-corner`, `bag-corner`, `set-corner`, `set-exact`, `stutter-exact`, `not-a-band`, `absorb` | `machines::MutatedBy`: a state may claim a contract exactly when its step keeps that contract's laws. Idempotence × consistency says which monoid the arrivals form: a list, a bag, a set, or words with each run squashed to one, which is not a band. |
| `Kleisli` | `stop-is-lift`, `fallible-sound`, `option-any-order`, `which-error`, `kept-sees-order` | A fold that stops at the first refusal is an ordinary fold on the lifted carrier; a fold into a state the caller keeps needs an order (`iter::Iterator::try_fold`). |
| `Prelude`, `Action`, `Segments` | `feed-++`, `feed-unique`, `segmentwise` | The action of a stream on a state: `items.fold(state)` twice is the fold of the chain. |
| `Meet` | `each⇒chained-meets`, `chained-meets⇒each`, `chained-not-meet`, `plain-is-unit`, `plain-is-not-top`, `chained-idem` | `execution::Chained`: a need met by each segment is met by the chain, with `Plain` its unit, so each fold call checks its own stream and the state carries no history. The converse holds in idempotence, order and exit, not in finiteness; `Plain` is no longer the top. |
| `Lattice` | `galois`, `transpose∃`, `pre∃-galois`, `image-⨾`, `pre∀-⨾`, `pre∀-∩`, `image-∪`, `pre∃-∪`, `both-galois`, `then-need`, `needMeet-exact`, `givenAnd-exact`, `folded-galois`, `parted-galois`, `meets-ends`, `rust-*` | `execution::lattice`: finiteness is the powerset of {ends, stalls, never}; every relation's image and universal preimage are a Galois connection; `Both` is the union relation; a fold's two meets are exact; the exit clause is two bits. |
| `Behaviour` | `take/filter/cycle/keep-sound/exact`, `stopLit-sound/exact`, `stopping-unsound`, `stopping-soundC`, `soundC-image`, `ends-vacuousC`, `fold-bound`, `fold-bound-weakest`, `chain/zip/merge/flat-sound/exact`, `chain-each`, `chain-converse-fails-*`, `pair-stops-when-both-stop`, `longer-literal`, `longer-rust-imprecise`, `lane-server`, `lane-unsound`, `interleaved-misses` | The relation tables against a model of runs: which are exact, and where `Stopping`, `Keyed` lanes and `Interleaved` miss a behaviour (sound only by the convention that an unseen endless run is a stall). `machines::Pair` stops exactly when both parts do. |
| `MayMust` | `pull-exact`, `meet2-exact`, `pull-⨾`, `pull-meet`, `rf-embeds`, `rf-not-closed`, `rf-enough-for-folds`, `fold-may`, `agree`, `differ`, `differ-*` | The pending variant: a fold refused exactly when `ends` is not a behaviour. Needs as sets to meet plus a set to stay inside; exact pullback and meets; where it and the ⊆ fold disagree. |
| `Couplings` | `cut-in-order`, `cut-depends-on-arrival`, `cut-is-a-part`, `cutting-bits`, `repeat-anywhere`, `repeat-not-anywhere-in-order`, `per-any-given`, `per-any-need`, `per-any-unordered`, `per-any-notkeyed`, `unordered-adjoint-except`, `weaker-refused-not-lower` | `Cutting`, `Square.absorb`, and `Per<AnyOrder, AnyOrder>` ≡ `AnyOrder` (refuted for `AfterRekey::Unordered` and `NotKeyed`). |
| `TryFeed` | `stops-at-a-prefix`, `kept-prefix-sees-order` | What a refused item leaves in a held state. |
| `Dfa` | `classes-are-positions`, `kernel`, `columns`, `trace-++`, `walk-ok`, `walk-refuses`, `walk-++` | `machines::DfaMachine`: the derived input classes are the kernel of the curried step (the coarsest correct classing); the Mealy trace composes past a prefix with no `Break`; a run is eaten as its items, or refused untouched where a cell breaks. |
| `Cayley` | `endo-hom`, `endo-unique` | `machines::Endo`: every fold is `Endo` after a `map` of its items to updates. |
| `Updates` | `three-forms`, `flattened-any-order`, `flattened-retry`, `block-retry-needs-order`, `try-endo-hom` | `execution::Flattened` at the level of the value a state folds to. |
| `Unit` | `one-fold-none`, `fold-is-run-or-empty`, `lift-hom`, `lift-unique`, `reduce-is-accumulate-option` | `Option` is the free unit: `Machine::fold_wrapped`'s `None`; `Machine::fold` is `fold_wrapped` with the machine's answer for no items (`machines::OfNothing`). |
| `PushFeed` | `through-is-pull` | Folding after a machine equals putting the machine in front of the sink (`push_based`). |
| `TreeFold` | `banana-apart`, `shared-not-banana`, `shared-commutative`, `descent-order-observable` | The pairing rule: two writers pair freely with a state each; sharing one, their writes must commute. `cata::Recursor` does not pair. |
| `Slots`, `Holes` | positions as lawful lenses; writes apart commute; at one position the last wins | `collections::Slots`. |
| `Keyed` | `key-order-irrelevant`, `map-values-keeps`, `rekey-demotes`, `merge-any`, `merge-any-order`, `number-resp` | What is said per key: a map of states needs nothing across keys (`execution::Keyed`); `map_values` keeps it, `rekey` does not (`execution::AfterRekey`); `merge` keeps each side's order and none across; `machines::PerKey`. |
| `Sorted` | `insert-commutes`, `sorted-is-bag-invariant`, `sort-keeps-the-bag` | `sorted()`: the order comes from the items, and repeats are kept. |
| `FirstSeen` | `ids-replay` | `machines::FirstSeen` may take a stream that may repeat. |
| `Outstanding` | `per-request`, `three`, `success-agrees`, `fail-together`, `error-differs`, `leftover-differs` | The deferred `apart`: request-level independence gives event-level independence, for any number of plans; with failure, which error is reported can differ. |

## Where the checking stops

* **Transport:** the models use owned values; the Rust lends by reference.
  No theorem depends on the payload, so the transport is shape-preserving —
  asserted, not proved.
* **Rims:** a green file proves its proof, not that its statement encodes the
  intended Rust claim. That correspondence is audited by hand.
* **Linearity:** Agda has no affine types. `Yoneda` shows what goes wrong
  without single use; where a law needs a value used once, that it is used
  once is a fact about Rust, to be witnessed in Rust.
* **Division of labor:** operational facts about Rust are witnessed in Rust:
  the `&Cell` counterexample for `Wysiwyg`, and the performance claims in
  `benches/`.
