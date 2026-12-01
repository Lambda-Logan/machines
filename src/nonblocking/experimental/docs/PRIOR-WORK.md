# Prior work for the effects design and the contract lattice

A synthesis of four deep-reading reports, written after the network was opened. The full
reports (4,100 lines, with a ledger of what was read for each source) are in `prior/`:
`PRIOR-POLY.md`, `PRIOR-EFFECTS.md`, `PRIOR-EFFECTS-ADDENDUM.md`, `PRIOR-PROOFS.md`, and the
first survey, `PRIOR-WORK.md`. They were written against the prototype this module grew from,
and name its paths. Marks: **[checked]** I opened the source myself; **[agent]** a reading
agent's report, not re-checked; **[agent's inference]** the agent's own argument, in no source.

## Verdict

1. The objects are known: a protocol is a polynomial functor, a plan a term of the free
   monad on it, a world a handler (a comodel when it has state), a machine a coalgebra,
   equivalently a lens. PolyFun (Lean 4) and Aberlé (Agda, 2026) use this vocabulary [agent].
2. **The closest existing system to the contract lattice is Hydro**, in Rust and in Lean,
   including the fourth corner. It was missed by the first survey. See below.
3. The theorems about schedules are not in anything read: the in-order adapter, concurrent
   equals sequential under a commutation hypothesis, the command barrier, and the condition
   for cancelling. They are proved in `../agda/` (see `AGDA.md`).
4. The Yoneda conjecture is right for "a machine is a lens" and wrong for defunctionalization.
5. One tag (`query`) was standing for three independent properties. The literature names
   them and says which can be declared per operation.

## The contract lattice: Hydro is the nearest neighbour

* **Rust** (hydro-project/hydro, b2c65c8): `Stream<T, L, Bound, Order, Retries>` with marker
  types `TotalOrder` / `NoOrder` and `ExactlyOnce` / `AtLeastOnce` [checked: the markers and
  the struct exist in `hydro_lang/src/live_collections/stream/mod.rs`]. A fold over `NoOrder`
  or `AtLeastOnce` compiles only with a commutativity or idempotence proof [agent].
* **Lean** (`hydro_lean/Hydro/Grades.lean`, 1,047 lines): four quotient carriers, one per
  corner, including `StutterSeq` (lists up to consecutive repeats) for
  `TotalOrder, AtLeastOnce`, which is the crate's fourth corner [checked: the file, the
  table in its header, `destutter`, `stutterSetoid`, `StutterSeq`]. The agent dates the file
  to 2026-11-11; the clone is shallow, so I could not confirm the date. The crate's own git
  history starts 2026-11-15 (squashed), so priority cannot be read from git either way.
* **Papers** [agent]: Fegaras and Maier 2000 (an order on property sets of {commutative,
  idempotent} as a typing rule for comprehensions; its idempotent, non-commutative point is
  a band, not the crate's corner); data-trace types (PLDI 2019: sequences, bags and per-key
  order as trace types); Meertens 1986 for the rule itself.
* **What the crate has that these do not** [agent]: the mechanized converse (a fold is blind
  to a corner's sameness exactly when it keeps the laws; six mechanizations read have
  sufficiency only); the stutter corner told apart from the band; finiteness as a three-atom
  powerset with `stalls`; the exit clause; adapters as relations with a Galois connection;
  nested `Per`; the product of four clauses; `--safe` with no quotients.
* **What Hydro has that the crate does not** [agent]: laws of user closures checked by
  Verus; commutativity conditional on a pairwise fact.
* The first survey's "contract lattice not found anywhere" is wrong for idempotence × order
  and overstated for finiteness; it holds for the exit clause and the four-clause product.

## Yoneda and defunctionalization

* **"A machine is a lens" is Yoneda for Poly**, applied to each state: `S → ⟦P⟧S ≅
  Poly(S·y^S, P)`. Niu and Spivak's own proof of Prop. 3.6 uses it; another Spivak paper
  proves the same by direct calculation. Mechanized in PolyFun
  (`Lens.fromPurePowerEquiv`) [checked: the definition exists] and in `Poly.agda`.
* **Defunctionalization is not Yoneda, co-Yoneda or a Kan extension.** Closure conversion is
  co-Yoneda (Boisseau and Gibbons, ICFP 2018, §3.4). Defunctionalization then picks one
  finite representation; Reynolds says the representations are correct but not unique; nLab
  says it violates existence and uniqueness of the exponential's universal property. Its
  correctness is a simulation (Pottier and Gauthier), which is what `Defun.code-simulates`
  proves [agent].
* In Poly terms the defunctionalized plan is a chosen coalgebra with a simulation into the
  free monad [agent's inference]. The statement shape is PolyFun's
  `implements_of_isSimulation` [checked: exists].
* The plan/world duality is stated outright by Setzer and Hancock (2005): client programs
  and server programs are coalgebras of two dual functors [agent].

## Three properties, not one tag

Names from Kammar and Plotkin (POPL 2012), Staton and Levy (POPL 2013), Carette et al.:

| property | name | per operation? | used for |
|---|---|---|---|
| commutes | Swap; the queries form a commutative sub-theory | per **pair** of operations | running together |
| safe to drop | Discard (affine) | yes | cancellation |
| safe to repeat | Copy (relevant) | **no** | caching |

* Kammar–Plotkin Theorem 13: Discard and the Swaps can be checked on operations (pairs for
  Swap); Copy, Weak Copy and Unique cannot. Counterexample in the paper: on a two-valued
  cell `lookup` and `update` are each idempotent, `lookup` then `update` is not [checked:
  I read Theorem 13 and the exceptions paragraph in the paper's text].
* The three are independent [agent; the counter and semilattice entries are the agent's
  inference]: read-only state has all three; nondeterministic choice commutes and discards
  but does not copy; one exception commutes and copies but does not discard; a counter
  commutes only; write-only state copies only.
* `query` is not "central": central means commuting with everything, commands included, and
  a state read is not central (Staton–Levy §2) [agent].
* **A sound cache rule** [agent's inference; nearest published result Kammar–Plotkin
  Thm 16]: cache only idempotent operations inside the pairwise-commuting set, and empty
  the cache at every operation outside it (every command).
* Design consequence: three tags (read-only; commuting only; command), with the cache
  emptied at commands. This is what the Agda refutations demanded from the other side.

## Independence rule = ApplicativeDo, restricted

The rule "consecutive asks that do not use each other's answers start together" is
ApplicativeDo's default heuristic restricted to flat runs [agent]. Differences:
ApplicativeDo builds a tree (two dependent chains side by side), looks through pure `let`s,
and is licensed by an unchecked law; Haxl requires every request to be read-only and has no
counterpart of `command`. Neither paper proves the transformation meaning-preserving (their
theorems are about cost); `Plans.Core.Sound.exec-is-seq` is that theorem.

## What nobody was found to have proved

* **Concurrent equals sequential under commutation.** Sequential swap laws exist on paper
  (Kammar–Plotkin Fig. 7; Bauer–Pretnar §7.2; Carette et al.; Hyland–Plotkin–Power Thm 8).
  No source defines a concurrent execution and proves it equal to the sequential one.
  PolyFun has `ActionsCommute` and a two-party schedule-independence theorem
  [checked: both exist]; its interchange law on terms is false
  (`handler_parallel_comp_fails`, in its test directory [checked]) for a reason that
  involves no state: a handler that maps one operation to zero or several shifts the pairing.
* **The in-order adapter.** Nearest: Verdi's sequence-number transformer (deduplicates, does
  not order), IronFleet's delivery layer (does both), hardware reorder-buffer proofs.
  `Ordered.run-ref` is the safety theorem in equational form. Gaps against those proofs:
  numbering invariants are assumed by representation; the window bound, fair-schedule
  liveness with feedback, and a world with state are unproved [agent].
* **Cancellation.** No source has an if-and-only-if. Prose sources give three sufficient
  conditions: read-only; "did not happen" atomic cancel (Trio, Kotlin, CQS); idempotent and
  retried. `Cancel.agda` proves the read-only branch; the atomic branch should be added as
  an alternative hypothesis [agent].
* **Replay.** `Race.Loop.live-is-replay` and `Race.replay-determined` match Durable Functions
  Lemmas 6.5 and 6.6 (hand proofs). No source models divergence detection; Temporal's documented
  check compares a command's kind and name, not its arguments [agent].
* **`plan!`.** Best prior proof: Ikebuchi, Erbsen, Chlipala (`ClConv.v`, no admits): strong
  bisimulation on labels, per program, terminating programs only. `Defun.code-simulates` is
  the same without look-ahead. Open: groups, `each!`, `call!`, `first!` [agent].

## Corrections worth keeping

* PolyFun's counterexample is not "the reason for the `query` tag"; it says to state
  interchange after interpretation, not on terms.
* Aberlé: no published Agda source (the arXiv bundle holds only the paper); his concurrency
  code is consistent (an earlier claim that it contradicts itself was a fetch-tool error and
  is retracted); Section 7 is assertion only.
* "The machine" is three objects: the plan as a machine, the world, and the crate's logic,
  which with many requests in flight is not a coalgebra of the protocol.
* The Poly book never uses "Mealy" or "free monad"; the free monad is in Libkind–Spivak.
* Hyland–Plotkin–Power's commutation definition relates two theories; the single-theory
  notion is Kammar–Plotkin's and the commutant.
* AEff has no timeout example; its cancellation works by never fulfilling a promise (stall
  and leak) and it has no notion of "safe to cancel".

## Reading limits

* Still unreachable: Führmann, Power–Robinson (definitions from three agreeing
  restatements), Kahn 1974, Bunkenburg, Danvy–Nielsen, Burch–Dill, Sawada–Hunt, and others
  listed in the reports. ACM, Microsoft Research, CiteSeerX, ScienceDirect and Cambridge
  were refused; HAL serves a challenge to scripts.
* Read through a question-answering fetch tool only (marked in the reports): among others
  Meertens, Fegaras–Maier, data-trace types, Pottier–Gauthier, Durable Functions, Lynch–Stark.
* Read in part: Hydro's Lean outside `Grades.lean`; IronFleet's proofs; six papers of the
  effects cluster were scanned for statements, not read cover to cover.
* Nothing was compiled (no Lean, no Coq).
