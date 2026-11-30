# Prior work on effects, read in depth: what the sources state and prove

Written 2026-11-20. Follows `PRIOR-WORK.md` (a first survey, used here only as a list of leads).
Design read from `/home/claude/effects-design.md`, `effects-ports-report.md`, `plan-macro-report.md`;
Agda effort read from the headers of `Plans.agda`, `Race.agda`, `Cancel.agda`, `Ordered.agda`.

## 0. How to read this file, and its limits

Marks on every claim:

* **[read]** I had the text itself in front of me today (a repo file, or PDF text extracted locally).
* **[fetch]** obtained today through the web-fetch tool. That tool returns a small model's extraction
  of the page (first 100,000 characters), not the page. Formulas marked [fetch] are that model's
  transcription. I did not see these papers page by page. **This is weaker than "read in full".**
* **[ran]** I executed it today.
* **[mine]** my inference. **[recall]** memory, unchecked.

**Update, same day.** The allowlist was widened and most papers were then downloaded with `curl`,
converted with `pdftotext` and read directly. Marks below were changed to [read] only for the parts
listed as read in the ledger; section 14 lists what changed. Original note: the session proxy at first refused direct downloads from arxiv.org, bahr.io, hal.science,
homepages.inf.ed.ac.uk, dl.acm.org and most other hosts (HTTP 403 on CONNECT). Only GitHub clones and
`raw.githubusercontent.com` work. So papers whose PDF or source sits in a GitHub repo were read
directly; the rest went through the fetch tool.

### Reading ledger

| source | how | exactly what | not read |
|---|---|---|---|
| Haxl, "There is no Fork" (ICFP 2014) | [read] PDF from `simonmar/simonmar.github.io@master:bib/papers/haxl-icfp14.pdf`, 13 pp., 1,397 text lines | sections 1 to 11, every line | reference list |
| ApplicativeDo (Haskell 2016) | [read] same repo, `applicativedo.pdf`, 13 pp., 1,393 lines | sections 1 to 8, every line | reference list |
| Xie et al., Parallel Algebraic Effect Handlers (ICFP 2024) | [read] `xnning/xnning.github.io@master:papers/icfp24parallel.pdf`, 33 pp., 1,831 lines | sections 3, 4, 7.4, 8, 9, 10 in full; theorem statements of 6.3 and 6.4 | sections 1, 2, 5 (examples), 6.1 and 6.2 (typing rules), 7.1 to 7.3, appendices |
| McBride, Totally Free | [read] literate source `pigworker/Totality@2d399c6` (2015-02-15), `Totality.lagda`, 1,350 lines; lines 1 to 1036 | sections 2 to 6: `General`, monad morphisms, recursion, petrol, `Delay` | sections 7 to 9 (lambda calculus, induction-recursion, discussion). The source is titled "Totality versus Turing-Completeness?"; it is the draft of the published paper, whose PDF I could not download |
| Selective functors (ICFP 2019) | [read] LaTeX source `snowleopard/selective@5175656`, `paper/*.tex`, 2,674 lines | `3-static.tex` and `4-haxl.tex` in full; `2-selective.tex` lines 660 to 765 (laws figure and its discussion); `5-free.tex` lines 86 to 160 | the rest only by keyword search |
| Interaction Trees repo | [read] `DeepSpec/InteractionTrees@284d422` (2026-11-02) | `Axioms.v` (54), `Interp/Interp.v` (92), `Events/Concurrency.v` (69), `Events/Nondeterminism.v` (66), `Eq/EqAxiom.v` (25) in full; every lemma statement of `InterpFacts.v` (410), `HandlerFacts.v` (357), `StateFacts.v` (337); monad-law statements and the `Vis` inversion lemmas in `Eqit.v` (1,575) | proofs; `UpToTaus.v`, `Rutt*.v`, `Basics/*`, `extra/*` |
| Interaction Trees paper | [read] PDF https://arxiv.org/pdf/1906.00046 (v2 text, 35 pp., 1,665 lines) by `curl` + `pdftotext` | section 2.2 from Figure 4 to Figure 5, section 3 (3.1 to 3.3, Figures 8 to 12) line by line; the future-work paragraph of section 9; keyword search of the whole text for axiom, UIP, concurrency, nondeterminism, commute | sections 1, 4 to 8 beyond the searched lines |
| Choice Trees repo | [read] `vellvm/ctrees@cabcf9b` (2026-09-14) | `Core/CTreeDefinitions.v` lines 1 to 140, `Interp/Refine.v` (90) in full, `examples/Yield/Par.v` lines 36 to 200 plus every statement (892), every statement of `examples/Yield/Lang.v` (515), the two admitted lemmas in `RecursionFacts.v`, CCS law names | `Eq/*` (9,000 lines of bisimulation theory), proofs |
| Choice Trees paper (POPL 2023) | [read] PDF https://arxiv.org/pdf/2211.06863 (32 pp., 1,802 lines) | section 7.2 around Lemma 7.1 line by line; keyword search of the whole text. The rest of section 4 to 6 is still only [fetch] | sections 1 to 6 line by line, related work |
| Newer choice-trees paper | **still unreachable**: hal.science answers every URL tried (`/document`, `/file/main.pdf`, `v1`, `v2`) with an Anubis JavaScript challenge page; `curl` cannot pass it. No arXiv copy found | nothing | all |
| Bahr and Hutton, Agda repo | [read] `pa-ba/calculating-compilers-for-concurrency@cfe1f62` (2023-07-10) | `CTree/Definitions.agda` (104), `CTree/Parallel.agda` (99), `CTree/IndexedBisimilarity/{Definitions,Parallel,MonadLaws,NonDeterminism}.agda` in full; every top-level signature of `Parallel/{Commutativity,Associativity,Congruence,Map,Decomposition}.agda`, `Interp.agda`, `Bind.agda`; `README.md` (299); the `Classical` module of `Bisimilarity.agda` | `CCTree/*`, `Calculations/*` |
| Bahr and Hutton, paper | [read] PDF https://bahr.io/pub/calcon%20paper.pdf (28 pp., 1,472 lines) | the lines stating the non-distribution of `>>=` over `∥⃗`, the codensity distributivity law, the classical step for indexed bisimilarity, by search with context. Section list and Figure 2 remain [fetch] | line-by-line reading of sections 3, 6, 8 |
| Program Adverbs repo | [read] `lastland/ProgramAdverbs@f7f6d5b` (2023-06-19) | `Adverb/StaticallyInParallel.v` (151) and `Examples/Haxl.v` (195) in full; `Transformers/Par.v` lines 12 to 140; `ClassesOfFunctors/Laws.v` commutative-applicative class | other adverbs, `Examples/NetImp.v` |
| Program Adverbs paper | [read] PDF https://arxiv.org/pdf/2207.05227 (32 pp., 1,587 lines) | section 3.4 in full (Figure 8, Lemma 3.7, Theorem 3.8) and the prose of section 5.1 | the rest remains [fetch] |
| Free applicative functors | [read] PDF https://arxiv.org/pdf/1403.0749 (29 pp., 1,163 lines) | section 11 in full; the lines of section 3.3 on order of effects. Propositions 1 to 4 remain [fetch] | sections 2 to 10 line by line |
| AEff Agda | [read] `danelahman/aeff-agda@54df716` (2023-07-24), 3,815 lines | README, every postulate, the statements of `progress`, `proc-progress`, the finality lemmas | proofs, typing rules |
| AEff paper (POPL 2021) | [read] PDF https://arxiv.org/pdf/2003.02110 (v3, 28 pp., 1,367 lines after removing running heads) | sections 1, 2, 3, 4 line by line (every reduction rule, typing rule and theorem); section 5.3; section 6 | sections 5.1, 5.2, 5.4, 5.5 (four of the five examples) and the references. **Still not the whole paper.** |
| Hyland, Plotkin, Power, sum and tensor | [read] PDF https://homepages.inf.ed.ac.uk/gdp/publications/Comb_Effects_Jour.pdf (43 pp., 1,763 lines) | section 4 from its start through Theorem 8 and Definition 6; Theorem 10 with proof; the discussion paragraph on `L_I/O ⊗ L_N`; the list of every numbered statement | sections 2, 3, 6, appendix line by line (statements still [fetch]) |
| Führmann, Direct models (TR ECS-LFCS-98-400) | **still [fetch] only.** `curl` to publish.lfcs.inf.ed.ac.uk and www.lfcs.inf.ed.ac.uk is refused (403); the journal copy is on sciencedirect (refused); link.springer.com answered with a client challenge | the earlier extraction; diagrams garbled | page-by-page reading |
| Power and Robinson, Premonoidal categories | **paper still not reached** (Cambridge refused; LFCS report host refused). Its definitions were read as restated in two papers I did read: Staton and Levy, "Universal Properties of Impure Programming Languages" (POPL 2013), [read] https://www.cs.ox.ac.uk/people/samuel.staton/papers/popl13.pdf, section 2 on commutativity and centrality and its state example; and Carette et al. Definition 2.8 | | the paper |
| Carette, Lemonnier, Zamdzhiev, Central Submonads | [read] PDF https://arxiv.org/pdf/2207.09190 (**v3, 29 Oct 2025**, 39 pp., 2,284 lines) | Definitions 2.3, 2.8, 3.1, 3.3, 3.5, 5.2; Theorems 3.2, 3.6, 3.10, 3.11, 4.16, 5.1 with proofs of 5.1; Examples 3.12, 3.13, 4.10; section 4.3 on commutants; the rules of the calculus including (S.central); future work | sections 6.3 to 6.5 proofs, appendices |
| Kammar and Plotkin, effect-dependent optimisations | [read] PDF https://www.cs.ox.ac.uk/people/ohad.kammar/publications/kammar-plotkin-algebraic-foundations-for-effect-dependent-optimisations.pdf (13 pp., 1,752 lines) | section 4 in full: Figure 7 (flattened by `pdftotext`; rows reassembled by me), Theorem 13, Corollary 14, Proposition 15, Theorem 16, Proposition 17; statements of Theorems 20 to 22 | sections 2, 3, 5, 6 |
| Bauer and Pretnar, An Effect System for Algebraic Effects and Handlers | [read] PDF https://arxiv.org/pdf/1306.6316 (29 pp., 1,517 lines) | end of section 7.1 and all of section 7.2 with its proof; section 8; list of numbered statements | sections 2 to 6 line by line |
| Biernacki et al., Abstracting Algebraic Effects (POPL 2019) | [fetch] https://ii.uni.wroc.pl/~ppolesiuk/papers/popl19.pdf | theorem list only | the rest |
| Lean `Std.Do` | [fetch] https://lean-lang.org/doc/reference/4.26.0-rc2/The--mvcgen--tactic/, first 100,000 of 369,824 chars | start of the chapter | most of it |
| Selective functors Coq | [read] `tuura/selective-theory-coq@b2d202f` (2020-03-12) | README; search for `Axiom`/`Admitted` | proofs |
| Koka, Frank, Effekt, Idris 2 | [read] file listings only of `koka-lang/koka@b66091b`, `frank-lang/frank@b5585a0`, `effekt-lang/effekt@fa85166`, `idris-lang/Idris2@a775fb6`: none contains a Coq, Agda, Lean, Isabelle or Twelf metatheory (Koka's `.lean` files are benchmarks) | | their papers: not read |
| Helium's Coq development | **unreachable**: bitbucket.org refused (403); `github.com/pl-uwr/helium` does not clone | | all |

## 1. Haxl and ApplicativeDo [read]

### 1.1 What the Haxl paper states

* **The types.** `data Fetch a = Done a | Blocked (Fetch a)`, later
  `data Result a = Done a | Blocked (Seq BlockedRequest) (Fetch a) | Throw SomeException`,
  `newtype Fetch a = Fetch { unFetch :: IORef DataCache -> IO (Result a) }` (sections 3, 5, 6, 8).
* **`<*>` versus `>>=`.** `<*>` runs both sides and, when both block, returns one `Blocked` holding
  the union of the requests (`Blocked (br1 <> br2) (c <*> d)`, Figure 3). `>>=` stops at the first
  `Blocked`. Section 5.4 says the Applicative laws hold but `<*> = ap` does not, literally.
* **`runFetch`** works in rounds: run to `Blocked`, call `fetch` on every collected request, repeat
  (section 5.1). `fetch :: [BlockedRequest] -> IO ()` fills an `IORef` per request. A round is a full
  join: nothing resumes until the whole round is fetched. Resuming on single results is listed as
  future work (section 11).
* **What is assumed about data sources.** Section 5.4, in my words: a `dataFetch` must have no
  observable side effect; all requests must be read-only; then concurrent, sequential and reordered
  execution cannot be told apart, and to the user it is as if `<*> = ap`. No theorem; no formal
  statement of the property.
* **The cache.** Section 6: `dataFetch` is memoised per run, so a repeated request returns the first
  result. Three cases are distinguished (never seen; fetched; seen in this round but not fetched, in
  which case the `IORef` is shared). Stated consequences: consistency within one run when the outside
  data changes; the rewrite `do x <- N; M ==> do x <- N; M[return x/N]`, valid "provided dataFetch is
  the only way to do I/O" and all requests are cached; replay of a run from a persisted cache with no
  fetching (section 6.2). The cache is never discarded within a run. The paper says a true snapshot
  would give a strong determinism claim, and that it does not have one across several sources.
* **Commutativity.** Section 7 says, in a phrase, "Our monad is commutative", and uses that to justify
  replacing `>>=` by `<*>`. Section 7's rewrite is
  `do p <- A; q <- B; ...  ==>  do (p,q) <- (,) <$> A <*> B` when no variable of `p` is free in `B`.
  The paper says the rewrite is not valid for every Applicative instance.
* **Exceptions.** Figure 5: when the left side is `Blocked` and the right is `Throw`, the result stays
  `Blocked`, so that the left side's exception, if any, wins. The stated reason is determinism of
  which exception is reported.
* **Side effects.** Section 9.3: allowed inside `Fetch` only if no `Fetch` operation can observe them
  (write-only instances, statistics); otherwise return them and perform them after `runFetch`.

### 1.2 What the ApplicativeDo paper states

* **Guarantee.** Section 2.1: the desugaring preserves meaning only if the instance satisfies the
  listed laws, in particular `<*> = ap`. Nothing checks this.
* **No reordering.** Section 2.3: turning `A; B; C[x1]; D[x2]` into `(A; C) | (B; D)` would swap `B`
  and `C` and is valid only in a commutative monad. The paper then says "The Haxl monad is not
  commutative", because of exceptions, and that the design never reorders statements.
  **This contradicts the Haxl paper's own sentence** (1.1 above); both are [read].
* **Syntax.** A statement is a bind, an expression, a `let`, or a parallel block `(l1 | ... | ln)`.
  A parallel block means the concatenation `l1 ++ ... ++ ln`; variables bound in one branch are not in
  scope in the others (section 3.1).
* **Rearrangement** (Figure 4), as the paper gives it:

  ```
  rearrange {s1;...;sn} = {s1}                          if n = 1
                        = split g1                      if k = 1
                        = {(split g1 | ... | split gk)} otherwise
     where g1...gk = segments {s1;...;sn}
  segments: boundary after si  iff  bv{s1..si} ∩ fv{si+1..sn} = ∅
  split {s1;...;sn} = {s1} if n = 1, else rearrange{s1..si} ++ rearrange{si+1..sn}
     for an i minimising cost
  cost_s {s1..sn} = Σ cost_a si ;  cost_a (p <- e) = 1 ;  cost_a (l1|...|ln) = max cost_s li
  ```

  `let` has cost 0 and a segment of only `let`s is attached to a neighbour (section 3.8).
* **Desugaring** (Figure 5): a final parallel block becomes `(\p1..pn -> e) <$> e1 <*> ... <*> en`;
  a non-final one becomes `join ((\p1..pn -> rest) <$> e1 <*> ... <*> en)`; a plain bind becomes `>>=`.
* **Stated theorems** (all about cost, none about meaning): Lemma 4.1 (monotonicity of optimal cost),
  Theorem 4.2 (if a sequence splits into two independent segments, putting them in parallel is
  optimal), Theorem 4.3 (sequential split when the two extreme splits differ in cost). Complexity
  O(n³) with memoisation.
* **What GHC does by default** (section 5.2): a heuristic, O(n²): split after the longest initial run
  of mutually independent statements. The optimal algorithm is an option.

### 1.3 Correspondence

| design piece | their object | relation | precise statement |
|---|---|---|---|
| consecutive independent `let … = ask!` started together | Haxl section 7 rewrite; ADo parallel block | **special case** | the design's rule is ADo's heuristic applied to flat runs of single asks: same test (`bv ∩ fv = ∅` on names), same "group, never reorder". ADo additionally nests: `({A; B} \| {C; D}); E` puts two dependent chains side by side. The design cannot (wall 5 of the plan report: sub-plans run one at a time) |
| an ask after a plain statement is not hoisted | ADo `let` has cost 0 and is merged into a neighbour segment | **mismatch** | ADo can look through `let` because Haskell `let` is pure; the macro cannot know a Rust statement is pure |
| "awaited in program order" | Haxl round: nothing resumes until all of the round is fetched; Figure 5's `Blocked`/`Throw` case | **same intent** | both hide arrival order by a join. Haxl proves nothing; it argues the exception case |
| `each!` | `mapM`/`sequence` mapped to `traverse`/`sequenceA` (Haxl 5.5) | **same** | traverse in the concurrent Applicative |
| `query` tag | "all our requests must be read-only" (5.4) | **mismatch in strength and place** | Haxl's is a blanket requirement on every request of the monad and is stronger (read-only implies commuting). The design's is per operation and weaker (queries commute with queries; `Plans.agda` `QueriesCommute`) |
| `command` barrier | none. Section 9.3: side effects only if unobservable, or after the run | **absent** | Haxl has no ordered operation inside `Fetch` |
| `Cached` tuner with a reasoning string | the request cache (section 6) | **same mechanism, different status** | in Haxl the cache is part of the semantics (it is what makes repeated requests agree); in the design it is an optional tuner resting on a stated claim about the world |
| recorded log and replay | persisted cache replays a run (6.2) | **analogy** | Haxl's log is keyed by request, not ordered; it cannot replay a race |
| `first!` | none in the 2014 paper. `pOr`/`pAnd` in the selective-functors paper (section 7 below) | | |

## 2. Program Adverbs [read: Coq, and paper sections 3.4 and 5.1; fetch: rest of paper]

* **Data type** (`Adverb/Statically.v`, reused): `EmbedA e | Pure a | LiftA2 f a b`.
* **Equational theory of `StaticallyInParallel`**, complete, from `StaticallyInParallel.v` [read]:

  ```coq
  | staticallyInParallel_congruence : a1 ≅ a2 -> b1 ≅ b2 -> liftA2 f a1 b1 ≅ liftA2 f a2 b2
  | staticallyInParallel_left_id    : liftA2 (fun _ => id) (pure a) b ≅ b
  | staticallyInParallel_right_id   : liftA2 (fun x _ => x) a (pure b) ≅ a
  | staticallyInParallel_comm       : liftA2 f a b ≅ liftA2 (flip f) b a
  | refl | sym | trans
  ```

  There is **no associativity and no naturality** rule. The law class is named
  `CommNonAssocApplicativeLaws`. The paper (section 3.4, [read]) gives a counterexample to
  associativity in its model and says no transformer is known that satisfies all applicative laws
  plus commutativity.
* **What it is interpreted into** (`Transformers/Par.v` [read]): sets of computations,
  `PowerSet I A`, with

  ```coq
  Definition liftA2Par f a b : PowerSet I C :=
    fun r => exists a', a a' /\ exists b', b b' /\
             (EqI (liftA2 f a' b') r \/ EqI (liftA2 (flip f) b' a') r).
  ```

  So commutativity holds because the meaning of `liftA2` is *the set of both orders*.
* **The theorem** [read]:

  ```coq
  Theorem soundness_of_staticallyInParallel :
    forall ... (interpE : forall A, E A -> I A) (x y : ReifiedApp E A),
      x ≅ y -> EqPowerSetI (interpI interpE x) (interpI interpE y).
  ```

  Hypotheses: `I` is a lawful applicative with congruence. **No hypothesis that the effects of `I`
  commute, and no conclusion that a parallel run equals a sequential one.** The theorem says: equal
  terms denote equal *sets of possible sequential runs*.
* **Haxl case study** (`Examples/Haxl.v` [read]): language `Purely ⊕ Statically ⊕ Dynamically ⊕ DataEff`
  with one effect `GetData : var -> DataEff K val`, interpreted into
  `Update A := (var -> val) -> A * nat`. The store is immutable; the number counts rounds:
  `bindUpdate` adds, `parUpdate` takes `max`. The only proved fact is an unnamed `Goal`:
  `parUpdate f a b m = parUpdate (flip f) b a m`. Three examples are evaluated by `Compute`. No
  theorem relates the cost model to Haxl, and no combined theory of the parallel adverb with the
  monad adverb is proved sound (the prose of section 5.1 [read] states none).
* **Axioms.** `_CoqProject` passes `-impredicative-set` [read]. No `Axiom` or `Admitted` in the repo
  [read: search]. The paper says the development is inconsistent with unique choice plus excluded
  middle [fetch].

| design piece | their object | relation | precise statement |
|---|---|---|---|
| a group of independent asks | a `LiftA2` tree | **same syntax** | the product is kept visible in the term |
| "arrival order cannot be seen" | `staticallyInParallel_comm` | **analogy only** | their law is validated by a nondeterministic meaning; the design's claim is determinism under a hypothesis on the world |
| `query` | nothing | **mismatch** | no hypothesis on handlers appears anywhere in the development |
| `command` | the `Dynamically` adverb | **analogy** | sequencing exists; no barrier, no interaction law |

## 3. Interaction Trees [read: repo, and paper sections 2.2, 3, 9; fetch: rest of paper]

* **Definition** [read]: `itreeF` with `RetF r | TauF t | VisF e k`, coinductive.
* **`interp`** [read, `Interp/Interp.v`]: for any `M` with `Functor`, `Monad`, `MonadIter`,
  `interp h := iter (fun t => match observe t with RetF r => ret (inr r) | TauF t => ret (inl t) | VisF e k => fmap (fun x => inl (k x)) (h _ e) end)`.
* **Laws, exact** [read, `InterpFacts.v`], all for the target `itree F` only:

  ```coq
  interp_ret     : interp f (Ret x) ≅ Ret x
  interp_tau     : interp f (Tau t) ≅ Tau (interp f t)
  interp_vis     : interp f (Vis e k) ≅ ITree.bind (f _ e) (fun x => Tau (interp f (k x)))
  interp_trigger : interp f (ITree.trigger e) ≳ f _ e
  interp_bind    : interp f (ITree.bind t k) ≅ ITree.bind (interp f t) (fun r => interp f (k r))
  interp_interp  : interp g (interp f t) ≅ interp (fun _ e => interp g (f _ e)) t
  interp_trigger_h : interp ITree.trigger t ≈ t
  eutt_interp'   : Proper (eutt RR ==> eutt RR) (interp f)
  ```

  `≅` is strong bisimulation, `≈` is equivalence up to taus, `≳` is one-sided. For state
  (`StateFacts.v`): `interp_state_ret`, `interp_state_vis`, `interp_state_bind` with `≅`;
  `interp_state_trigger` with `≈`. Monad laws `bind_ret_l`, `bind_ret_r`, `bind_bind` hold with `≅`
  (`Eqit.v`). Handlers form a category with coproducts and iteration (`HandlerFacts.v`).
  **There is no statement of these laws for an arbitrary `MonadIter` target** in the files I read;
  the paper says targets must satisfy iteration laws [fetch, section 4.1].
* **Axioms** [read]. `Axioms.v` re-exports `eq_rect_eq` (UIP), `classic`, `choice`,
  `functional_extensionality`, and declares `Axiom guarded_choice`. Files that import any of them:
  `Eqit.v`, `Paco2.v`, `Rutt*.v`, `SimUpToTaus.v`, `Traces.v`, `TranslateFacts.v`,
  `FunctionFacts.v`, `Props/*`. `InterpFacts.v`, `HandlerFacts.v`, `StateFacts.v` import none
  directly; they depend on `Eqit.v`. In `Eqit.v` the UIP-using lemma is

  ```coq
  (* This assumes UIP. *)
  Lemma eqit_inv_Vis : eqit RR b1 b2 (Vis e k1) (Vis e k2) -> forall u, eqit RR b1 b2 (k1 u) (k2 u).
  ```

  and an axiom-free `eqit_inv_Vis_weak` sits beside it. `Eq/EqAxiom.v` declares
  `Axiom bisimulation_is_eq : t1 ≅ t2 -> t1 = t2`, opt-in. I did not run `Print Assumptions`.
* **Concurrency** [read]. `Events/Concurrency.v` is 69 lines: `spawnE`, `rr_match`, `round_robin`,
  `run_spawn`. **It contains no lemma at all.** `Nondeterminism.v` defines `Or : nondetE bool` and
  `choose`; no lemma. A search for "commut" over the repo finds only "interp commutes with bind" and
  commutativity of the coproduct of event types. The paper names concurrency and nondeterminism as
  future work [read, section 9].

| design piece | their object | relation | precise statement |
|---|---|---|---|
| plan, read sequentially | finite tau-free `itree` | special case | free-monad term |
| world as handler; running a plan | `interp h` | same | `interp_ret`, `interp_bind`: running is a monad morphism |
| a world over a world | `interp_interp` | same | composition of handlers |
| independent asks in flight together | nothing | **absent** | `bind` is the only composition |
| `query`, `command`, `first!`, cancellation | nothing | **absent** | |

## 4. Choice Trees [read: repo, and paper section 7.2; fetch: rest of paper]

* **Definition.** Paper (POPL 2023, [fetch]): `Ret | Vis e k | brS n k | brD n k`, finite branching;
  `brS` takes a silent step, `brD` does not. Repo today [read]: 
  `RetF r | StuckF | StepF t | GuardF t | VisF e k | BrF (c : B X) k`, with the branching interface
  `B` a parameter. **The repo no longer matches the 2023 paper's definition.**
* **Equivalences** [fetch]: `equ` (coinductive structural equality; monad laws hold for it), strong
  bisimilarity `~` on a labelled transition system with labels `tau | obs e v | val v`, weak
  bisimilarity, trace equivalence, strong simulation `≲`.
* **Interpretation** [fetch]: Lemma 5.1, `interp h` preserves `~` only for *simple* handlers (each
  event goes to `Ret x` or `trigger f`); a counterexample is given for others.
* **What a scheduler is.** Two things:
  1. `refine` resolves branch nodes by a handler `h : B ~> M`. The theorem [read, `Refine.v`]:

     ```coq
     Theorem refine_ctree_ssim : forall (t : ctree E B X) (h : B ~> ctree E B'),
       (forall X c, pure_finite (h X c)) -> refine h t ≲ t.
     Theorem refine_state_ssim : ... refine h t s (≲ Lrr) t.
     ```

     A (stateful) scheduler is such an `h`; the result of scheduling is simulated by the tree.
  2. In the yield/fork case study, `schedule : forall n, vec n -> option (fin n) -> completed`
     [read, `Par.v`]: with no focused thread it emits `Yield` then
     `Br (branchn (S n))` over which thread runs next; a `Fork` adds a thread; other events pass
     through. The choice of thread is a branch node, left unresolved.
* **Results in the case study** [read]:

  ```coq
  Lemma schedule_permutation n (v1 v2 : vec n) i (p q : fin n -> fin n)
    (Hpq : forall i, p (q i) = i) (Hqp : forall i, q (p i) = i)
    (Hsb1 : forall i, v1 i ~ v2 (p i)) (Hsb2 : forall i, v2 i ~ v1 (q i)) :
    schedule n v1 (Some i) ~ schedule n v2 (Some (p i)).
  Lemma commut_forks s1 s2 :
    interp_concurrency (Fork s1 (Fork s2 Skip)) ~ interp_concurrency (Fork s2 (Fork s1 Skip)).
  Lemma interp_fork_assign_assign s :
    interp_imp (Fork (Assign "x" (Lit 2)) (Assign "x" (Lit 1))) s ~ interp_imp (Assign "x" (Lit 2)) s.
  ```

  The first says the *set of behaviours* does not depend on the order of the thread pool. **It is not
  a determinism or schedule-independence result**: the tree still branches over every schedule. The
  last is one worked example. CCS: `paraC`, `paraA`, `para0p` up to `~`, and
  `equiv_bisims : ⟦t⟧ ~ ⟦u⟧ <-> Operational.bisim t u` [read: names and statements].
* **Status** [read]: `Unset Universe Checking` in 18 places; two `Admitted` in
  `Interp/RecursionFacts.v` (`Proper_interp_mrec`, `rec_as_interp`); no `Axiom` found by search.

| design piece | their object | relation | precise statement |
|---|---|---|---|
| `first!(a, b)` | a branch node whose index is "which arrived first" | analogy | a ctree keeps all outcomes; a recorded log is one `refine` |
| replay from a log | `refine h` with `h` reading the log | analogy [mine] | `refine h t ≲ t`: a replayed run is one of the tree's runs |
| product of independent asks | nothing | **absent** | their parallel composition interleaves and is observable |
| deterministic result under any schedule | nothing | **absent** | only permutation invariance of the pool |

## 5. Bahr and Hutton, Calculating Compilers for Concurrency [read: Agda, and the paper's law and non-law passages; fetch: rest of paper]

* **Type** [read]: `now v | later p | p ⊕ q | ∅ | eff e c`, with `later` taking a sized coinductive
  `∞CTree`. `interpSt : S → (∀ {B} → S → E B → CTree F (B × S) ∞) → CTree E A i → CTree F A i`.
* **Parallel composition** [read, `Parallel.agda`]:

  ```agda
  p ∥ q = p ⦉ q ⊕ p ⦊ q ⊕ p ⋈ q          -- left steps, or right steps, or both synchronise
  eff e c ⦉ q = eff e λ r → c r ∥ q       -- (and symmetric for ⦊)
  now v ⋈ now w = now (v , w)
  eff e1 c1 ⋈ eff e2 c2 = e1 ⇄ e2 >>= λ (r1 , r2) → c1 r1 ∥ c2 r2
  p ∥⃗ q = map proj₂ (p ∥ q)
  record Concurrent E : _⇄_ : E A → E B → CTree E (A × B) ∞ ; ⇄-sym ; ⇄-step
  ```

  `∥` is a nondeterministic interleaving: every order of the two sides' effects is a branch.
* **Laws proved**, all for step-indexed bisimilarity `p ~[ i ] q` [read]:

  ```agda
  >>=-assoc, >>=-return, return->>=, map-id, map-∘
  ⊕-unit-l, ⊕-unit-r, ⊕-assoc, ⊕-idem, ⊕-comm, ⊕-distr : (p ⊕ q) >>= f ~[ i ] (p >>= f) ⊕ (q >>= f)
  ∥-comm   : p ∥ q ~[ i ] map swap (q ∥ p)
  ∥⃗-assoc : (p ∥⃗ q) ∥⃗ r ~[ i ] p ∥⃗ (q ∥⃗ r)
  ∥⃗-comm  : (p ∥⃗ q) ∥⃗ r ~[ i ] (q ∥⃗ p) ∥⃗ r
  ∥-cong, ∥⃗-cong ; ∥-map : map (map× f g) (p ∥ q) ~[ i ] map f p ∥ map g q
  ∥⃗-map-l, ∥⃗-map-r ; return-∥⃗ : return v ∥⃗ p ~[ i ] p
  interpSt-cong ; interpSt-map : map g (interpSt st f p) ~[ i ] interpSt st f (map g p)
  ```

  **No law relates `∥` to sequential composition**, and none could for the design's purpose: `∥`
  denotes all interleavings. The paper states that `>>=` does not distribute over `∥⃗` on plain
  trees, which is why codensity trees are introduced [read, section 4]. The paper also declines
  the law that would let a handler's scope extend past a bind and keeps only `interp-fmap` [fetch, 7.3].
* **Flags and postulates** [read]: every file has `--sized-types`; some add `--copatterns`,
  `--guardedness`. One postulate in the whole repo:
  `postulate ¬¬-elim` inside `private` in `module Classical` of `CTree/Bisimilarity.agda`, used to
  relate plain bisimilarity to the indexed one. The law files import `IndexedBisimilarity`, not that
  module. One `TERMINATING` pragma, in `Calculations/Lambda.agda`.
* **`--safe`** [ran]: Agda 2.6.3 here answers "Cannot set OPTIONS pragma --sized-types with safe
  flag". So no file can be reused as is. The proofs are inductions on the index `i` over an
  inductively defined transition relation; they do not use sizes themselves. For the design's
  loop-free plans the tree is inductive, `later` disappears, and the same proof shape goes through
  under `--safe` [mine].

| design piece | their object | relation | precise statement |
|---|---|---|---|
| `first!` | `∥` (three-way choice) | analogy | their `∥` observes interleaving everywhere; the design confines that to `first!` |
| independent asks as a product | nothing | **mismatch** | their product-typed `∥` is not order-hiding |
| world with state | `interpSt` | same | stateful handler; only congruence and `fmap` laws proved |

## 6. Xie et al., Parallel Algebraic Effect Handlers [read]

* **Constructs.** `for x : n. e` and a third handler clause `traverse ↦ f_t`. Rules (Figure 1):

  ```
  (traverse) handle h s F[for x:n. e] → f_t n s ℓ k
             ℓ_i = λs. handle h s e[x:=i],  k = λs. λxs. handle h s F[xs]
  (parallel) ∀ 0 ≤ i < n. e[x:=i] ↦* v_i   ⟹   F[for x:n. e] ↦ F[⟨v_0,…,v_{n-1}⟩]
  ```

  `F` is an evaluation context with no handler frame. So a `for` runs in parallel only once every
  handler has been pushed inside it; each handler decides, in `traverse`, how its state is split
  among the bodies and merged afterwards. Default clause: `λn. λs. λℓ. λk. k s (for i:n. (ℓ.i) s)`.
* **Proved** (paper proofs): Lemma 6.1 (erasure of values), Theorem 6.2 (if `e1` steps to `e2` in the
  typed calculus, the erasures step or are equal), Theorem 6.3 (preservation), Lemma 6.4 and
  Theorem 6.5 (progress for pure programs). Nothing else.
* **Equation stated, not proved**: `F[for x:n. e] ≡ x ← for x:n. e; F[x]` for pure contexts only.
* **Left open**, section 10: whether "reasonable" parallel handlers should satisfy laws. The paper
  says that requiring a parallel program to equal its unrolled sequential program is too strong for
  its own examples: `accum` with `exc`, and its random-number handler, give different results in the
  two readings. Section 7.4 says the pure and the concurrent backend "should" agree on pure
  programs; that is a remark, not a theorem.
* **No mechanisation** is mentioned.

| design piece | their object | relation | precise statement |
|---|---|---|---|
| `each!(items, \|i\| R(i))` | `for i:n. perform op (xs.i)` under the default `traverse` | special case | their bodies may be whole computations with their own control flow; `each!` takes one request per item |
| answers in input order | rule (parallel) returns `⟨v_0,…,v_{n-1}⟩` | same, by definition | index order is built into the rule; nothing relates it to a concurrent run |
| `query` | a handler whose `traverse` gives each body the same state and discards their states | analogy [mine] | the paper has no tag; parallel meaning is whatever `traverse` says |
| `command` barrier | calling `ℓ.i` outside a `for` (sequential) | analogy | mentioned as possible and "to be avoided" |
| "parallel equals sequential" | section 10 | **open, and doubted by the authors** | |

## 7. Selective functors and free applicatives

**Selective functors** [read: sections 3, 4, laws].

* **Static analysis claim.** A `Task k v = forall f. Selective f => (k -> f v) -> f v` can be run in
  `Over [k]` and `Under [k]` to get an over- and an under-approximation of its dependencies without
  running it. The exact set is not computable: conditional effects are in the over- but not the
  under-approximation. The laws deliberately do not require `pure (Right x) <*? y = pure x`, so that
  `Over` is lawful.
* **Haxl section** (section 4): a `Selective Haxl` instance whose `Blocked`/`Blocked` case explores
  both sides; `pOr`, `pAnd` evaluate both arguments in parallel and stop when the answer is known,
  the other side being abandoned and cancelled. The paper says data fetches are not observable
  effects and that Haxl's parallel instance rests on that; and that `pOr`/`pAnd` are
  nondeterministic with respect to exceptions. **This is the nearest prior statement of "cancel the
  orphan": informal, and for read-only fetches.**
* **Mechanisation** [read: README, search]: Coq proofs that listed instances are lawful; free rigid
  selective functor with Functor and Applicative laws; the Selective proof is marked "to be
  completed"; three free theorems are `Axiom`s; `FreerRigid.v` has eight `Admitted`.

**Free applicatives** [read: section 11; fetch: the rest]. `FreeA f` is `Pure a` or `f (b -> a) :$: FreeA f b`. Proposition 2:
it is an applicative; Proposition 4: left adjoint to the forgetful functor, with `raise`/`lower`.
Static analysis: `count` of effects by pattern matching; listing all options of a parser through a
`Const` applicative. What is fixed before running: the effects and their arguments. What is not: the
order the interpreter chooses. **Not mechanised**: section 11 reports that an Agda attempt failed
(the parametricity equation is inconsistent with a Σ-type encoding) and suggests containers.

| design piece | their object | relation | precise statement |
|---|---|---|---|
| the step graph "known before the plan runs" | `Over`/`Under`; `count`; `raise` into `Const` | **special case** | for a group of independent asks the set of requests is known exactly (free applicative). Across a dependent ask or a `match`, only the *places* are known, not the requests: that is the selective over-approximation, not the applicative guarantee |
| `first!` with the loser abandoned | `pOr`/`pAnd` | analogy | theirs returns a combined Boolean, not a sum of which side won |
| cancellation safe for queries | "fetches are not observable effects" | informal precedent | no statement, no proof |

## 8. Premonoidal categories, central effects, tensor of theories

Sources now read directly: Hyland–Plotkin–Power (HPP), Kammar–Plotkin (KP), Carette–Lemonnier–
Zamdzhiev v3 (CLZ), Staton–Levy (SL). Still not read: Power–Robinson itself; Führmann only [fetch].

**Commuting and central** [read: SL section 2]. For morphisms `t : Γ1 → A`, `u : Γ2 → B`,
*t commutes with u* if, for all `v`,
`t ↝ x. u ↝ y. v ≡ u ↝ y. t ↝ x. v` (both variable orders). *t is central* if it commutes with
every `u`. A premulticategory in which all morphisms are central is a multicategory. Their state
example: with state set `S`, the central morphisms are exactly those with
`t(a, s) = (t1(a), s)`: they neither change **nor read** the state. The Kleisli structure of a monad
is a multicategory iff the monad is commutative.

**Premonoidal centre** [read: CLZ Def. 2.8, credited to Power–Robinson]. `f : X → Y` in the Kleisli
category `C_T` is central if for every `f' : X' → Y'` the square
`(Y ⊗r f') ∘ (f ⊗l X') = (f ⊗l Y') ∘ (X ⊗r f')` commutes. The central morphisms form the
premonoidal centre `Z(C_T)`, a symmetric monoidal subcategory.

**Commutative monad** [read: CLZ Def. 2.3]: the two composites `TX ⊗ TY → T(X ⊗ Y)` through the
left strength `τ` and the right strength `τ'` agree. [read: KP section 4] names them the double
strengths `ψ = μ ∘ L str' ∘ str` and `ψ̃ = μ ∘ L str ∘ str'`.

**Centre of a monad** [read: CLZ]. Def. 3.1 (on Set):
`ZX = { t ∈ TX | ∀Y. ∀s ∈ TY. μ(T τ'(τ(t, s))) = μ(T τ(τ'(t, s))) }`.
Theorem 3.2: `Z` is a commutative submonad of `T` and `Set_Z ≅ Z(Set_T)`. Def. 3.3 central cone;
Prop. 3.4: `(X, f)` is a central cone iff `f` is central in `C_T`. Theorem 3.11 (three equivalent
conditions for the centre to exist). Theorem 5.1 (Centrality), for a strong submonad `S` of `T`:
(1) every `(SX, ι_X)` is a central cone, iff (2) the embedding `C_S → C_T` lands in `Z(C_T)`; these
imply `S` is commutative; if `T` is centralisable they are equivalent to (3) `S` is a submonad of the
centre. Def. 5.2: such an `S` is a **central submonad**. Example 3.12: the centre of the writer monad
`− × M` is `− × Z(M)`. Example 4.10: the centre of the continuation monad is the identity monad
when `S` has two or more elements. The calculus rule [read]:

```
Γ ⊢ M : S A    Γ ⊢ N : T B    Γ, x:A, y:B ⊢ P : T C
---------------------------------------------------------------- (S.central)
Γ ⊢ do_T x ← ιM; do_T y ← N; P  =  do_T y ← N; do_T x ← ιM; P : T C
```

Theorem 6.19: the syntactic model is sound and complete; Theorems 6.22, 6.23: internal language.
No mechanisation is mentioned anywhere in the text (searched for Agda, Coq, Isabelle, mechanis-).

**Commutant** [read: CLZ section 4.3, citing Wraith and Lucyshyn-Wright]. In a Lawvere theory `T`,
`f : A^n → A^n'` and `g : A^m → A^m'` *commute* iff `f^m' ∘ g^n = g^n' ∘ f^m` up to the canonical
isomorphism. For a subtheory `S`, the commutant `S⊥` is the subtheory of all morphisms commuting
with those of `S`. `T⊥` is the centre; any subtheory of `T⊥` is central. Theorem 4.16: the centre of
the monad of `T` corresponds to `T⊥`. A theory of commutants for monads with a calculus is listed as
future work.

**Tensor and sum** [read: HPP section 4]. Definition 5: `L ⊗ L'` is the theory with maps from `L`
and `L'` such that for all `f : a → b` in `L`, `f' : a' → b'` in `L'`,
`(f × b') ∘ (a × f') = (b × f') ∘ (f × a')`. Equationally, for binary `f` and ternary `g`:
`f(g(x11,x12,x13), g(x21,x22,x23)) = g(f(x11,x21), f(x12,x22), f(x13,x23))`.
Proposition 2: `⊗` is symmetric monoidal with the initial theory as unit. Theorem 8:
`Mod(L ⊗ L', C) ≃ Mod(L, Mod(L', C))`. Theorem 10: `T_{L_S ⊗ L} ≅ T_L(S × −)^S`. The sum `L + L'`
has both sets of operations and equations and no others (section 3; Corollary 3 for exceptions).

**Discard, Copy, Swap** [read: KP section 4, Figure 7; the text says that in each row all conditions
are equivalent in any model]:

| optimisation | program equation | semantic condition | algebraic condition | examples given |
|---|---|---|---|---|
| Discard | `M to x. return ⋆ = return ⋆` (utilitarian form `x ← M; N = N`) | `T_ε` **affine**: `η_1 : 1 → |F_ε 1|` is an isomorphism | for all ε-terms `t`: `t(x,…,x) = x` | read-only state; convex, upper, lower semilattices |
| Copy | run `M` once and use the result twice | `T_ε` **relevant**: `ψ ∘ δ = L δ` | for all ε-terms `t`: `t(t(x11,…,x1n),…,t(xn1,…,xnn)) = t(x11,…,xnn)` | lifting, exceptions, read-only and write-only state, the three semilattice theories |
| Swap | `M1 to x1. M2 to x2. N = M2 to x2. M1 to x1. N` for `M_i : F_{ε_i} A_i` | the translations `T_{ε1⊆ε}`, `T_{ε2⊆ε}` **commute**: `ψ ∘ (m1 × m2) = ψ̃ ∘ (m1 × m2)` | every `t = T1(t')` commutes with every `s = T2(s')` (the tensor equations) | `T1 → T1 ⊗ T2 ← T2`, e.g. distinct global memory cells |
| Weak Swap, Isolated Swap | Swap with one or both results unused | Swap's condition with one side (both sides) restricted to a repeated variable; holds when `T_{ε2}` (resp. `T_{ε1}`) is affine | | read-only state, semilattices |

Theorem 13 [read]: for Discard, Pure Hoist and Hoist the condition holds for a theory iff it holds
for each operation `f`; **for the Swap conditions it holds iff it holds for each pair of operations**
`f1`, `f2`. Copy is *not* checkable operation by operation (their counterexample:
`lookup(λa. update_0 x_a)` in global state). Corollary 14: the conditions pass to sums. Theorem 16:
when relevance passes to sums and tensors. KP credit the semantic characterisations to Führmann and
say Discard holds iff the theory is affine.

**Führmann** [fetch, unchanged]: copyable `f ; δ_B = δ_A ; (f ⊗ f)`, discardable `f ; !_B = !_A`
(Def. 20), central (Def. 15), Prop. 44 (central iff the two `let` orders agree for every program).

Which notion matches what [mine], checked against `Plans.agda` and `Cancel.agda` [read]:

* `QueriesCommute` is, for the state monad `D → Ans × D`, SL's "p commutes with q" for every pair of
  queries; equivalently KP's Swap condition with `ε1 = ε2 =` the queries; equivalently the HPP
  equation between two operations of one theory. By KP Theorem 13 the pairwise, per-operation form
  is enough for all terms built from queries. **That theorem is the published justification for a
  per-operation `query` tag.**
* So: **the query subtheory `Q` is commutative, `Q ⊆ Q⊥`** (commutant taken in the world's theory).
  It is **not central** (`Q ⊆ T⊥` fails): by SL's state example a central operation may not even
  read the state.
* **Command barrier**: no equation between a command and anything else is assumed, i.e. commands
  are not in `Q⊥`; the combination is HPP's sum-like default. In premonoidal terms a command is a
  non-central morphism, and program order is the `let` order.
* **Cancellation** needs KP's Discard: the cancelled operations generate an **affine** theory
  (Führmann: discardable). `Cancel.agda`'s `ReadOnly q = ∀ d → nxt q d ≡ d` is that for state.
  `QueryNotEnough` is "commutative does not imply affine".
* **`Cached`** needs KP's Copy: a **relevant** theory (Führmann: copyable). KP Theorem 13 warns that
  this one cannot be checked per operation. The Interaction Trees paper proves one instance
  [read, section 3.1]: `interp_state (x ← get;; y ← get;; k x y) s ≈ interp_state (x ← get;; k x x) s`.

## 9. Algebraic effects and handlers, mechanised

| system | what is proved | mechanised | ordering or concurrency theorem | mark |
|---|---|---|---|---|
| Eff effect system (Bauer, Pretnar, LMCS 2014) | Thm 4.1 progress and preservation; Cor. 4.2 safety; Prop. 3.2 small-step = big-step; denotational soundness 5.4, adequacy 5.8; equations in sections 6, 7 | Twelf: the effect system, operational semantics, safety, Prop. 3.2. The denotational and equational results are paper proofs | **yes, on paper**: section 7.2, two `let`-bound computations using disjoint references may be swapped; section 7.1, operations on distinct instances commute | read (7.1 end, 7.2, 8), fetch (rest) |
| AEff (Ahman, Pretnar) | progress (3.3, 4.3), preservation (3.6, 4.7), result forms are final (3.2, 4.2) | Agda: `progress`, `proc-progress`, preservation by intrinsic typing, finality. Postulates `fun-ext`, `ifun-ext`, and the parameters (`BType`, `Σₛ`, `payload`, …). Tested with Agda 2.6.1; no `--safe` | **none.** The paper shows the sequential part is not confluent and calls the semantics nondeterministic. No fairness, no ordering theorem | read (Agda statements; paper sections 1 to 4, 5.3, 6) |
| Helium line (Biernacki et al.) | POPL 2019: type soundness (Thm 2.7), machine correspondence (4.4, 4.5) | not stated in the part fetched; Coq code unreachable; logical relations for the 2018 paper is [recall] | none | fetch, recall |
| Koka | paper not read | none in the language repository [read: file listing] | not known | unread |
| Frank | paper not read | none in the language repository [read: file listing] | not known | unread |
| Effekt | paper not read | none in the language repository [read: file listing] | not known | unread |
| Lean `Std.Do` | Hoare triples and weakest preconditions for `do` programs (`PredTrans`, `WP`, `WPMonad`, `SPred`, `mvcgen`) | it is a verification tool, not a metatheory | none seen; no free monad or handler in the part fetched | fetch |
| Idris 2 effects | not looked at | | | none |

AEff in the design's terms [read: paper sections 2 to 4, 5.3, 6]: an operation call is a signal `↑op(V, M)` that does not block; its
answer comes back as an interrupt `↓op(V, M)`; `promise (op x ↦ M) as p in N` installs a one-shot
handler; `await p until ⟨x⟩ in M` is the only blocking form. Broadcast:
`↑op(V,P) ∥ Q ⇝ ↑op(V, P ∥ ↓op(V,Q))`. Interrupt rules: discarded at `return`; pushed past an
outgoing signal; a matching promise fires (`let p = M[V/x] in ↓op(V,N)`), a non-matching one is
passed. Remote call (section 5.3): send `call` with an id, install a guarded handler for the matching
`result`, return a thunk that awaits it. Cancellation there stalls the continuation and is said to
leak.

| design piece | AEff object | relation | precise statement |
|---|---|---|---|
| ask, answer arrives later | signal, then interrupt, then promise fulfilled | **same shape** | `ask!` is `↑call; promise (result …) as p in await p …` |
| request numbers | call ids matched by a guarded handler | same | by hand in AEff |
| in-order delivery | none | **absent** | interrupts arrive in broadcast order; no theorem |
| cancellation | stalling | weaker | no result |

## 10. McBride, Turing-Completeness Totally Free [read: sections 2 to 6 of the draft source]

```agda
data General (S : Set)(T : S -> Set)(X : Set) : Set where
  !!   : X -> General S T X
  _??_ : (s : S) -> (T s -> General S T X) -> General S T X
foldG : (X -> Y) -> ((s : S) -> (T s -> Y) -> Y) -> General S T X -> Y
g G>= k = foldG k _??_ g
call : (s : S) -> General S T (T s) ;  call s = s ?? !!
PiG S T = (s : S) -> General S T (T s)
morph : (KM : Kleisli M)(h : (s : S) -> M (T s)) -> General S T X -> M X
morph KM h = foldG return (_>>=_ o h)
```

Statements:

* `foldGUnique`: anything satisfying `foldG`'s equations is `foldG`. `foldGFusion`.
* `GeneralKLaws : KleisliLaws GeneralK` (the monad laws).
* `morphMorphism : (KM : Kleisli M)(KLM : KleisliLaws KM) -> (h : (s : S) -> M (T s)) -> KleisliMorphism GeneralK KM (morph KM h)`.
  The target's laws are a hypothesis.
* `morphOnly`: every monad morphism `m` out of `General S T` is `morph KM (m o call)`.
* `expand f = morph GeneralK f`; `already = morph MaybeK (\ s -> no)`;
  `petrol f n = already o penguin f n o f` with `penguin f (suc n) = penguin f n o expand f`. So the
  fuel semantics is a composite of morphisms. The text states, without a formal proof in the part
  read, that `petrol f n s` is monotone in `n`.
* `delay f = morph DelayK \ s -> later (delayter f (f s))`: the `Delay` semantics, by sized types.
* A caution the paper makes itself: `engine n : Delay _ X -> Maybe X` is **not** a monad morphism
  unless `n` is zero, with a two-line counterexample.

Axioms and flags: `{-# OPTIONS --copatterns #-}`; sizes are postulated and bound as builtins;
`postulate .ext` (function extensionality, as an irrelevant field) is used in every equational proof
(`foldGUnique`, `foldGFusion`, `morphFusion`, `MaybeKL`). The `Delay` monad laws are not proved in
the paper (it refers to Abel and Chapman, up to bisimilarity). Not `--safe`.

| design piece | McBride | relation | precise statement |
|---|---|---|---|
| protocol with typed answers | `S`, `T : S -> Set` | same | container |
| plan (sequential reading) | `General S T X` | same | free monad |
| world | `h : (s : S) -> M (T s)`, run by `morph` | same | `morphMorphism`, `morphOnly`: worlds are exactly the monad morphisms |
| `call!` recursion, no loops | `PiG`, `expand`, `petrol`, `delay` | same | recursion as a request for the plan itself |
| independent asks | nothing; the text notes a free *applicative* would exclude nested recursion | absent | |

## 11. Where the first survey was wrong or overstated

1. **Haxl.** It read only the abstract and reported "no commutativity assumption". The body requires
   every request to be read-only with no observable side effect (5.4) and says the monad is
   commutative (7). The ApplicativeDo paper says the opposite about the same monad (2.3: not
   commutative, because of exceptions) and for that reason never reorders. Both facts were missed.
2. **Program Adverbs.** It called the design's independent asks a "special case" and said `query` "is
   the claim that the world validates the commutativity equation". The mechanised theorem has no
   hypothesis about the world: commutativity holds because `liftA2` denotes the set of both orders.
   The parallel theory also drops associativity and naturality, which the survey did not say. The
   relation is "same syntax, different semantics".
3. **Premonoidal / central.** It named `query` as "central morphisms" from memory. By the definition
   the design and `Plans.agda` actually use (queries commute with queries), `query` is a
   *commutative sub-theory*, not central. Section 8.
4. **Bahr and Hutton.** "One module postulates double-negation elimination" is true but misleading:
   the postulate is private to a `Classical` module that only relates two notions of bisimilarity;
   every law is proved without it. "Proved laws for parallel composition" needs the qualifier that
   their `∥` is an interleaving choice, so none of those laws is the design's product law.
5. **Choice trees.** The yield/fork study was listed as if it bore on schedule independence. Its one
   general result is invariance under permuting the thread pool. Also unreported: the repo's
   definition has changed since the paper, and two lemmas are `Admitted`.
6. **Interaction trees.** Mostly right. Missing: the interp laws are proved for `itree` and `stateT`
   targets only; an axiom-free weak inversion lemma exists beside the UIP one; `Concurrency.v`
   contains no lemma of any kind.
7. **Xie et al.** "Special case (`each!`)" is too strong in one direction: their `for` bodies are
   arbitrary effectful computations and the meaning of parallelism is user-defined per handler. The
   survey also did not report that the authors themselves give examples where parallel and unrolled
   results differ.
8. **Eff.** Filed under "type soundness … background, recall". The effect-system paper contains a
   (paper-proved) commutativity law for computations over disjoint references. It is the closest
   thing in the handler literature to the design's interchange law, and it was missed.
9. **Free applicatives.** Listed as "snippet, unknown". The paper is not mechanised and reports a
   failed Agda attempt, with the reason.
10. **Selective Coq.** "Three admitted parametricity theorems" is right but incomplete: there are
    also eight `Admitted` in `FreerRigid.v` and the Selective-laws proof is unfinished.
11. **McBride.** "Every way of answering requests gives a monad morphism (fuel, …)" needs the
    paper's own caveats: the target's monad laws are a hypothesis, extensionality is postulated, and
    the fuel-indexed observer of `Delay` is explicitly not a morphism.

## 12. Answers

### (a) Is the design's independence rule ApplicativeDo, and where does it differ?

It is ApplicativeDo's default heuristic, restricted. Same: the test is syntactic
(no name bound earlier in the run is free later in it), statements are grouped and never reordered,
and a group is joined before what follows. Differences:

1. **Shape.** ADo builds a tree (segments, then a cost-optimal or heuristic split), so two dependent
   chains can run side by side. The design groups only flat runs of single `ask!`/`each!`.
2. **What licenses it.** ADo: the law `<*> = ap` of the instance, unchecked; Haxl's instance breaks
   the letter of it and appeals to read-only requests. The design: a per-operation tag plus a
   run-time barrier, so a monad with ordered operations is still handled correctly. ADo and Haxl have
   no counterpart of `command`.
3. **Pure statements.** ADo looks through `let` (cost 0). The design stops at any plain statement.
4. **Exceptions.** Haxl keeps the left exception by staying `Blocked`; the design's "await in program
   order" does the same job for all answers.
5. **Guarantees.** ADo's theorems (4.1 to 4.3) are about its cost measure. Neither paper proves the
   transformation meaning-preserving for Haxl. `Plans.agda`'s `exec-is-seq` is that missing theorem.

### (b) The correct name of `query`, the command barrier, discardable and copyable

Confirmed on direct reading, with one sharpening (the commutant) and exact references.

* **`query`**: the queries **pairwise commute** (Staton–Levy 2013, section 2, "t commutes with u":
  `t ↝ x. u ↝ y. v ≡ u ↝ y. t ↝ x. v`). As a theory: the query subtheory `Q` is **commutative**,
  `Q ⊆ Q⊥`, where `S⊥` is the commutant (Carette–Lemonnier–Zamdzhiev section 4.3). As an optimisation:
  Kammar–Plotkin's **Swap** with `ε1 = ε2 = Q`, condition "translations commute", Figure 7; checked
  per pair of operations by their **Theorem 13**. Equation: Hyland–Plotkin–Power **Definition 5**.
  `Plans.agda`'s `QueriesCommute` is this for state.
* **Not central.** Central = commutes with everything (Staton–Levy section 2; Carette et al.
  Definitions 2.8, 3.1, 5.2 and Theorem 5.1). In the state model the central operations are the pure
  ones.
* **Command barrier**: commands lie outside `Q⊥`; nothing is assumed, as in Hyland–Plotkin–Power's
  **sum** (section 3). A command is a non-central morphism of the premonoidal Kleisli category.
* **Discardable** (cancellation): Kammar–Plotkin **Discard**, theory **affine**, `t(x,…,x) = x`,
  `η_1` an isomorphism (Figure 7; per operation by Theorem 13). Führmann Def. 20 [fetch].
* **Copyable** (`Cached`): Kammar–Plotkin **Copy**, theory **relevant**,
  `t(t(x11..),…,t(..xnn)) = t(x11,…,xnn)`, `ψ ∘ δ = L δ` (Figure 7; **not** per operation).

### (c) An existing theorem "if the handlers commute then parallel and sequential agree"?

Still no, after direct reading. No source read defines a concurrent execution and proves it equal to
the sequential one from a commutation hypothesis. What exists:

* Kammar–Plotkin Figure 7 with Theorem 13: Swap of two computations is valid iff their theories
  commute, and it suffices to check pairs of operations. Paper proof (the proof of 13 is one
  sentence: induction over terms). Sequential swap only.
* Bauer–Pretnar section 7.2: for computations over two *different* reference instances,
  `H1[H2[let x1 = c1 in let x2 = c2 in c]] ≡ H1[H2[let x2 = c2 in let x1 = c1 in c]]`, proved by
  induction on `c1` and `c2`. The paper describes it in a phrase as letting one "transpose, or run
  in parallel" such computations; no parallel semantics is defined. Not in the Twelf development.
* Carette et al. rule (S.central) with Theorems 6.19, 6.22, 6.23. Paper proofs; central, so
  stronger than what queries satisfy.
* Hyland–Plotkin–Power Theorem 8. Staton–Levy: Kleisli is a multicategory iff the monad commutes.
* Not this: Program Adverbs Theorem 3.8 (read: the paper says in so many words that commutativity
  is not satisfied by every applicative and that soundness is with respect to the PowerSet
  transformer); choice trees Lemma 7.1 (permutation of the pool); AEff (non-confluent by its own
  examples); Haxl (asserted); Xie et al. (open).

So `exec-is-seq` is, as far as this reading goes, new as a statement about schedules, and its
hypothesis is exactly Kammar–Plotkin's Swap condition restricted to the queries.

### (d) Does any source prove the in-order adapter?

No. Haxl delivers per round after a full join and names per-result resumption as future work. Xie et
al.'s rule returns the array in index order by definition. AEff delivers interrupts in broadcast
order and proves nothing about it. Interaction trees, choice trees and Bahr–Hutton have no
reorder buffer. `Ordered.agda` (`run-ref`, `ordered-prefix`, `map-async-is-map`) has no counterpart
in this cluster.

### (e) What the Agda effort should cite, port, or prove itself

**Cite.**
* Hyland, Plotkin, Power for the commutation equation and sum versus tensor; Power–Robinson and
  Führmann for central, copyable, discardable; Carette et al. for commutative versus central
  submonads; Kammar–Plotkin Figure 7 and Theorem 13 for Discard/Copy/Swap as algebraic conditions and
  for checking Swap per pair of operations; Staton–Levy section 2 for "commutes with" versus "central".
* Marlow et al. 2014 and 2016 for the grouping rule, with the two contradictory sentences about
  commutativity quoted side by side; Mokhov et al. for abandoning the loser of a parallel
  conditional.
* McBride for plans, worlds as monad morphisms (`morphMorphism`, `morphOnly`) and recursion by fuel.
* Xie et al. section 10 as the published statement that the parallel-equals-sequential law is open.
* Bauer–Pretnar section 7.2 as the nearest handler-calculus swap law.

**Port (statements, small).**
* McBride's `morph`, `morphMorphism`, `morphOnly`, stated pointwise so that no extensionality
  postulate is needed under `--safe --without-K`.
* The interaction-tree law names for the same facts (`interp_ret`, `interp_bind`, `interp_interp`),
  as the vocabulary readers will expect.
* From Bahr and Hutton, only the proof shape (transition relation plus induction), and only if
  `first!` is ever given a tree semantics. Their files cannot be imported under `--safe`.

**Prove (not found anywhere).**
* Parallel run under the barrier discipline equals the sequential run, given `QueriesCommute`
  (`exec-is-seq`): done; state it as "queries form a commutative sub-theory" and add the remark that
  it is not centrality.
* The same for nested groups (ADo's tree), if the macro ever grows them.
* The in-order adapter (`Ordered.agda`): done; it is the one result with no prior statement.
* Cancellation: discardable implies orphan-safe, and commutative does not (`Cancel.agda`): done; name
  the tags after Führmann.
* `Cached`: sound iff the cached operations are copyable. Not yet stated in the Agda headers I read.
* Replay for `first!` as refinement of a choice (the log is a resolution): `Race.agda` has
  `live-is-replay`; the link to choice trees' `refine h t ≲ t` is a citation, not a port.

## 13. Still unread, and why

* **Power–Robinson**, the paper itself: Cambridge is refused; the LFCS report hosts are refused
  (403). Its definitions are quoted from Staton–Levy and Carette et al., both read.
* **Führmann**: LFCS hosts refused; sciencedirect refused; Springer returned a client challenge.
  Remains [fetch].
* **Newer choice-trees paper**: HAL serves an Anubis JavaScript challenge to `curl`.
* **Helium's Coq code**: bitbucket refused; no GitHub mirror cloned.
* **Koka, Frank, Effekt, Idris 2 papers**: not read. Only the repositories' file lists were checked
  (no mechanised metatheory in them).
* **Hazel, Actris**: not opened; they are program logics and do not bear on (a) to (e).
* **Read in part only** (see ledger): AEff sections 5.1, 5.2, 5.4, 5.5; Interaction Trees sections
  4 to 8; Choice Trees sections 1 to 6; Bahr–Hutton sections 3, 6, 8; Program Adverbs outside 3.4
  and 5.1; free applicatives sections 2 to 10; Hyland–Plotkin–Power sections 2, 3, 6; Kammar–Plotkin
  sections 2, 3, 5, 6; Bauer–Pretnar sections 2 to 6. Statements quoted from those parts keep the
  mark [fetch].
* No Coq was compiled and no `Print Assumptions` was run.

## 14. What changed on direct reading

Corrections to what the fetch tool or memory had given:

1. **Carette et al.: every number was wrong.** The fetch extraction numbered an older layout
   (Def. 10, Thm 12, Thm 16–18, Thm 35, Def. 36, Thms 62/65/66). In arXiv v3 they are Def. 3.1,
   Thm 3.2, Thms 3.6/3.10/3.11, Thm 5.1, Def. 5.2, Thms 6.19/6.22/6.23. Section 8 now uses the v3
   numbers. Content was right.
2. **Carette et al.: the commutant was missed.** Section 4.3 defines commuting morphisms of a
   Lawvere theory and the commutant `S⊥`, and Theorem 4.16 identifies the centre with `T⊥`. The
   fetch summary said the paper "does not discuss" the relation to theories. This gives the exact
   name for `query`: `Q ⊆ Q⊥`.
3. **Kammar–Plotkin: the slide table was wrong.** Read-only state satisfies Discard *and* Copy *and*
   the weak swaps; the slides' extraction had denied it Copy. The paper also contains two things the
   slides' extraction lacked: the statement that each row of Figure 7 is an equivalence, and
   Theorem 13 (operation-wise checking for Discard and Swap, and its failure for Copy).
4. **State reads are not central: now a quotation, not my inference.** Staton–Levy's state example
   characterises central morphisms as `t(a, s) = (t1(a), s)`.
5. **Bauer–Pretnar 7.2 is about distinct instances.** The swap law is for `ι1 ≠ ι2` (two cells),
   including updates. The earlier wording "disjoint references" was right; what is new is that the
   paper itself says the law lets such computations run in parallel, without defining that.
6. **AEff.** Confirmed: rules, Theorems 3.3, 3.6, 4.3, 4.7, Lemmas 3.2, 4.2, non-confluence with two
   examples (3.2), ordering remark (in section 6, not a theorem), cancellation by stalling with a
   stated memory leak (5.3). Added from reading: the paper names validating Kammar–Plotkin-style
   optimisations, e.g. `↓op(V, M) ⇝* M` when `ι(op) = ⊥`, as future work; a denotational semantics
   is future work; the Agda development uses the least fixed point for interrupt annotations and an
   explicit coercion for subsumption.
7. **Interaction Trees paper.** Confirmed Figures 5 and 11. Added: section 3.1 proves a copy law for
   `get` from the state-interpreter equations. No mention of axioms or UIP anywhere in the paper
   text (searched), so the axiom facts come only from the repository.
8. **Program Adverbs.** Confirmed Lemma 3.7 and Theorem 3.8 and the "we do not know" sentence. The
   fetch tool had flagged a possible inconsistency between Definition 3.4 ("lawful") and the missing
   associativity; the paper addresses it by restricting the theory to the four laws of Lemma 3.7.
9. **Bahr–Hutton.** Confirmed: `>>=` does not distribute over `∥⃗`; the codensity version does; the
   classical step is stated in the paper as using excluded middle. The correct URL is
   `bahr.io/pub/calcon paper.pdf`; the path used before was a dead link.
10. **Free applicatives.** Confirmed section 11 word for word in substance (failed Agda attempt;
    containers as the compromise).
11. **Memory items.** Koka, Frank, Effekt, Idris 2: their repositories contain no mechanised
    metatheory. I withdraw the [recall] claim about a Coq proof for Effekt's System C: not checked,
    not found in the repository.
12. **Nothing in answers (a), (d), (e) changed.** (b) is sharpened and referenced; (c) is confirmed
    negative with a better nearest neighbour (Kammar–Plotkin Theorem 13).
