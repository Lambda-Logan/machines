# Prior mechanized work on effects and concurrent effect handling, related to effects-proto

Surveyed 2026-11-20. Design read from `effects-design.md`, `effects-ports-report.md`,
`plan-macro-report.md` (crate snapshot b75f54d).

Marks on every claim:

* **[read]** I fetched the source today (paper page, PDF, or a shallow clone of the repo) and it says this.
* **[snippet]** seen only in a search result title or listing.
* **[recall]** from memory, not checked today.
* **[mine]** my own inference from what I read. Not a claim made by any source.

Repo dates are the date of the newest commit in my shallow clone on 2026-11-20.

## 1. Verdict

1. **Yes, most of the design is known, under several names.** The protocol is a polynomial functor (container); a plan is a term of the free monad on it; a world is a handler; a machine is a coalgebra, equivalently a lens out of `S·y^S`. Two mechanized libraries state this vocabulary almost word for word: PolyFun (Lean 4) and Aberlé's Agda development (2026) **[read]**.
2. **Closest bodies of work:** (a) polynomial-functor interaction libraries, PolyFun and Aberlé; (b) interaction trees and choice trees (Rocq), with Agda, Lean and Isabelle ports; (c) Haxl-style applicative concurrency, mechanized in Coq as the "StaticallyInParallel" program adverb **[read]**.
3. **`plan!` as a compiler** has a direct precedent: Ikebuchi, Erbsen and Chlipala derive explicit-state machines from freer-monad coroutines in Coq, with a generated equivalence proof **[read]**.
4. **Not found mechanized anywhere:** the in-order adapter theorem (a reorder buffer makes order-needing logic deterministic under any completion order) for effect handlers; the four-clause contract lattice and admission by `Satisfies`; a `query`/`command` tag with commands as barriers and a proved interchange law; the claim that cancelling an orphaned query is safe.
5. **Partly covered only on paper or in drafts:** record/replay equivalence (Durable Functions, paper proofs; one unreviewed Lean draft), and laws for parallel handlers (listed as future work by the ICFP 2024 paper) **[read]**.

## 2. Closest matches

### 2.1 PolyFun (Lean 4, Verified-zkEVM)

* Link: https://github.com/Verified-zkEVM/PolyFun, commit 7773162, 2026-11-18. Lean v4.36.0. Active **[read]**.
* What it is: a library where an interface is a polynomial functor (requests `A`, responses `B a`), a program is `FreeM P α`, a handler supplies answers, and explicit-state machines and interaction trees are other views of the same behaviour **[read: README, docs/guides/computation-models.md]**.
* What it proves, from module docstrings **[read]**:
  * `Lens/Yoneda.lean`: the Yoneda lemma for polynomials (`Lens (y^S) Q ≃ Q.Obj S`), and that every natural transformation between extensions is the action of exactly one lens. Cites Niu and Spivak by page.
  * `Dynamical/Basic.lean`: a dynamical system with states `S` is by definition a lens out of the self-monomial of `S`; Moore machines are the special case.
  * `Dynamical/DynComputation*.lean`: a hidden-state machine that either asks or returns; sequential composition denotes monadic bind; `Implements` relates a machine to a free program.
  * `Free/Parallel.lean`: lockstep parallel composition of two free programs over Aberlé's parallel sum `P ∥ Q ≃ (P + Q) + (P ⊗ Q)`. It respects unit, symmetry and associativity. It is **not** bifunctorial for arbitrary handlers; a counterexample is recorded, and the docstring says an interchange law "needs an additional scheduling or commutativity discipline".
  * `Interaction/Concurrent/Independence.lean`: independent frontier events commute (`diamond`); `Interleaving` builds trace equivalence on it.
  * `Interaction/Concurrent/Refinement.lean`: forward simulation between concurrent processes.
  * `ITree/*`: itrees as the M-type of `F + C α + y`, with strong and weak bisimulation, and bridges between free programs, resumptions and itrees.
* Axioms: the repo has an axiom-sweep script that allows only Lean's standard axioms; one module documents an explicit `Classical.choice` use and says M-type bridges inherit that footprint **[read]**. So it is not constructive.
* Relation to the design: **same objects** for protocol, world, plan (sequential reading), and machine. The parallel-composition counterexample is the formal reason the design needs the `query` tag **[mine]**. No reorder buffer, no query/command tag, no cancellation **[read: file listing; not every file opened]**.
* Reuse: port statements, not code. It is the best map of which theorems hold "on the nose" and which need a hypothesis.

### 2.2 Aberlé, "Compositional Program Verification with Polynomial Functors in Dependent Type Theory" (Agda)

* Link: https://arxiv.org/abs/2604.01303 (April 2026). No repository URL is given in the paper **[read]**.
* What it is: interfaces are polynomials, implementations are Kleisli maps for the free monad, specifications are dependent polynomials (pre and post conditions), operational semantics is a coinductive Mealy machine, composition is by wiring diagrams **[read]**.
* Encoding **[read: Appendix D as summarised by the fetch tool]**: one module with `--without-K --guardedness`; `Poly = Σ Set (λ A → A → Set)`; `data Free` with `return` and `bind`; `record Mealy` coinductive; `prog→mealy`. No postulates appear. `--safe` is not mentioned. No standard library dependency.
* Main results: implementations compose along wiring diagrams; verifications compose the same way; a verified implementation transports a dependent Mealy machine. The two main theorems are argued by sketch in the text; the categorical section is stated as a framework **[read]**.
* Concurrency: the parallel sum `∥` and `bothProg` are in Appendix A as definitions, not worked verifications **[read]**.
* Does not cite interaction trees or Hancock and Setzer; does not use Yoneda **[read]**.
* Relation: **same objects**, same prover, same flags the Agda effort is likely to use. It is the nearest thing to "the Agda effort already exists". It does not cover ordering, races, replay, or cancellation.
* Reuse: adopt the encoding. Cite for free monad, Mealy semantics, and the parallel sum.

### 2.3 Interaction Trees (Rocq) and ports

* Link: https://github.com/DeepSpec/InteractionTrees, commit 284d422, 2026-11-02. Active. Paper: https://arxiv.org/abs/1906.00046 **[read]**.
* What it is: `itree E R` is coinductive with `Ret`, `Tau`, `Vis e k`, where `E : Type → Type` gives each event its answer type **[read: `theories/Core/ITreeDefinition.v`]**. The paper describes itrees as a coinductive variant of free monads, with equivalence by weak bisimulation that ignores silent steps **[read: abstract]**.
* Axioms: the README lists UIP, functional extensionality, excluded middle and choice. UIP is needed for inverting `Vis` nodes; excluded middle and choice only in the `extra` trace and Dijkstra-monad parts **[read]**.
* Concurrency: `Events/Concurrency.v` is a short round-robin scheduler over a `Spawn` event, with a comment that it has no synchronisation primitives. No determinism theorem there **[read]**.
* Relation: **a loop-free plan, read sequentially, is a finite itree with no `Tau`**, that is, a free-monad term **[mine]**. It is not "exactly an itree" in two ways **[mine]**: (1) itree bind is sequential, so "independent asks are in flight together" is invisible in the tree and must live in the handler or in extra structure; (2) plans are inductive, and need coinduction only when recursion by `call!` is unbounded.
* Ports:
  * Lean: ISTA-PLV/coinductive, commit 80c6b70, 2026-11-19, marked early development; itrees on a polynomial-functor coinductive type that works with `partial_fixpoint` **[read]**. PolyFun `ITree` (above).
  * Isabelle/HOL: isabelle-utp/interaction-trees, commit c3809ea, 2026-11-12; used for reactive systems and RoboChart **[read: README]**.
  * Agda: a single-page translation by J. Prieto-Cubides, https://jonaprieto.github.io/plt/Foundation/InteractionTrees.html. It uses `--type-in-type`, a `NO_POSITIVITY_CHECK`, a `TERMINATING` pragma, and postulates the equivalence laws **[read]**. Not reusable as a foundation.
* Descendants **[read: abstracts and READMEs]**: Vellvm (https://github.com/vellvm/vellvm, 7f0610c, 2026-11-18); Program Logics à la Carte (Coq, Iris; logic fragments per effect, including concurrency; https://research-explorer.ista.ac.at/record/21052); Guarded Interaction Trees with preemptive concurrency (https://github.com/logsem/gitrees, d399582, 2026-06-23; https://arxiv.org/abs/2512.11577).
* Reuse: vocabulary and the handler/interp laws. Do not port the library; Agda with containers avoids its UIP need (see section 5).

### 2.4 Choice Trees (Rocq), and Bahr and Hutton's choice trees (Agda)

* CTrees: https://github.com/vellvm/ctrees, commit cabcf9b, 2026-09-14. Active. Paper: https://arxiv.org/abs/2211.06863 **[read]**.
  * Itrees with native nondeterministic branching; strong and weak bisimulation, simulations, trace modules; case studies CCS and cooperative threads with `yield` and `fork` **[read: abstract, `theories/Eq`, `examples/Yield`]**.
  * The README says universe checking is switched off locally in several places **[read]**.
* Bahr and Hutton, "Calculating Compilers for Concurrency": https://github.com/pa-ba/calculating-compilers-for-concurrency, commit cfe1f62, 2023-07-10. Agda 2.6.3, stdlib 1.7.2. Not maintained since **[read]**.
  * Agda choice trees `now | later | ⊕ | ∅ | eff`, parallel composition operators, concurrent effect handlers, step-indexed bisimilarity, monad laws, and laws for parallel composition **[read: README, `CTree/Definitions.agda`]**.
  * Uses `--sized-types`; one module postulates double-negation elimination; some `TERMINATING` pragmas with separate termination proofs **[read]**.
* Relation: `first!` is a binary choice node whose resolution is the arrival order; a recorded log is one resolution of the choices **[mine, analogy]**. Everything except `first!` needs no choice node.
* Reuse: the Agda repo is the only Agda source I found with proved laws for parallel composition of effectful trees. Learn from it; its flags rule out `--safe`.

### 2.5 Program Adverbs (Coq): Haxl's applicative concurrency, with commutativity as a law

* Link: https://arxiv.org/abs/2207.05227; artifact https://github.com/lastland/ProgramAdverbs, commit f7f6d5b, 2023-06-19 **[read]**.
* What it is: reified (not normalised) functor, applicative, selective and monad structures, each with its own equational theory. "StaticallyInParallel" has the applicative data type plus the equation `liftA2 f a b ≅ liftA2 (flip f) b a`, which the paper notes is not an applicative law. The Haxl case study uses that adverb for batched fetches and the monad adverb for sequential ones, interpreted into an update monad **[read]**.
* The paper presents no headline Haxl theorem; the development relies on impredicative `Set` **[read]**.
* Relation: **special case and analogy.** A run of adjacent independent `ask!`s is a term of the "in parallel" adverb; `query` is the claim that the world validates the commutativity equation; a `command` is a point where only the monad adverb applies **[mine]**. No reorder buffer and no barrier rule.
* The Haxl paper itself (https://simonmar.github.io/bib/nofork-2014_abstract.html) is not mechanized and its abstract states no commutativity assumption **[read]**.
* Reuse: the idea that commutativity is an extra equation of a named theory, attached to syntax that keeps the product visible.

### 2.6 Ikebuchi, Erbsen, Chlipala: state machines from coroutines (Coq)

* Link: https://adam.chlipala.net/papers/CoroutinesPOPL22; artifact https://github.com/mit-plv/certifying-derivation-of-state-machines-from-coroutines, commit 3bd8f71, 2021-10-30. Needs Coq 8.9.1 exactly. Dormant **[read]**.
* What it is: coroutines written with freer monads are compiled by a Coq tactic into explicit-state code; compilation is a search for an equivalence proof between source and target. Case study: a TLS core **[read]**.
* Caveat: the clone has `Admitted` in `Defun.v` and `TLS.v`, and one `Axiom` in `TLS.v` **[read: grep]**.
* Relation: **same transformation as `plan!`** at the level of intent: direct-style code over a request signature to a first-order state type plus step function, with a per-program proof **[mine]**. It does not treat independence or products.
* Reuse: the proof shape (per-program certificate, not a once-and-for-all compiler proof) fits a macro. Do not port the code.

### 2.7 Agda standard library containers and free monad; McBride's `General`

* stdlib: https://github.com/agda/agda-stdlib, commit 014be05, 2026-11-18. `Data.Container.FreeMonad` and `Data.Container.Indexed.FreeMonad` are both `--without-K --safe` **[read]**.
  * The file explains that `μ (C ⋆C X)` fails Agda's positivity check (issue #693), so the free monad is given as its own data type with conversions to and from the `μ` form. Only raw functor, applicative and monad records are provided; I saw no law proofs in that file **[read]**.
  * The indexed version uses `Command`, `Response`, `next`: a protocol whose available requests depend on a state **[read]**.
* McBride, "Turing-Completeness Totally Free": https://personal.cis.strath.ac.uk/conor.mcbride/TotallyFree.pdf. `General S T X` is the free monad on `Σ S (λ s → T s → −)`; a recursive call is a request; every way of answering requests gives a monad morphism (fuel, `Delay`, Bove–Capretta domain). Literate Agda, with postulated extensionality and sized types **[read]**.
* Relation: **same object** as a plan with `call!` recursion: no loops, recursion as a request to an oracle for the plan itself **[mine]**.
* Reuse: adopt stdlib containers and free monad directly. Cite McBride for recursion-as-request.

### 2.8 Iris-based handler logics: Hazel, blaze, Affect

* Hazel (de Vilhena and Pottier): separation logic for effect handlers on Iris, in Coq. One-shot continuations enforced by a dynamic flag; multi-shot breaks the frame rule and gets a separate logic (Maze). A "protocol" is a contract between handler and handlee relating an effect's payload to a predicate on the result. Case studies include control inversion and an asynchronous-computation library **[read: thesis, https://devilhena-paulo.github.io/thesis/de-vilhena-thesis.pdf]**. Repo https://gitlab.inria.fr/cambium/hazel: not reachable from here.
* blaze (POPL 2026): relational separation logic for handlers, Rocq and Iris, all results mechanised. Two handler-based async/await libraries are proved to refine a truly concurrent implementation **[read: https://iris-project.org/pdfs/2026-popl-blaze.pdf]**.
* Affect (POPL 2025): affine type and effect system; one-shot continuations are affine values; soundness by a logical relation in Iris; examples include cooperative concurrency with `async`/`await`. https://github.com/ovanr/affect, commit debf81d, 2025-03-03 **[read]**.
* Relation: **analogy.** Hazel's protocol is a logical specification of one effect; the design's protocol is the signature. The match is on "handler must implement, client may rely on". Affect is the nearest formal account of why a continuation should be affine, which bears on the crate being affine **[mine]**.
* Reuse: learn only. These are program logics for a heap language, not models of a plan algebra.

## 3. Table of everything found

Relation key: **same** = same mathematical object; **special** = the design's piece is a special case, or vice versa; **analogy** = resembles, no exact correspondence stated.

| work | prover | year | what is formalized | relation | reuse | mark |
|---|---|---|---|---|---|---|
| PolyFun | Lean 4 | 2026, active | Poly, lenses, Yoneda, free monad, machines as lenses, itrees, parallel sum, concurrent processes, independence | same (protocol, plan, machine, world) | port statements | read |
| Aberlé, CPV with Poly | Agda | 2026 | Poly, free monad, dependent polynomials, coinductive Mealy, wiring diagrams, parallel sum | same | adopt encoding | read |
| Interaction Trees | Rocq | 2020, active | coinductive free monad with silent steps, weak bisimulation, handlers, iteration | special (plan = finite, tau-free itree) | vocabulary, laws | read |
| Choice Trees | Rocq | 2023, active | itrees plus nondeterministic branching; bisimulations; CCS, yield/fork | analogy for `first!` | learn | read |
| Bahr–Hutton choice trees | Agda | 2023, dormant | choice trees, parallel composition, bisimilarity laws, compiler calculations | analogy; only Agda source with parallel laws | learn | read |
| Program Adverbs | Coq | 2022, dormant | reified applicative/selective/monad theories; parallel adverb with commutativity; Haxl example | special (independent asks) | idea | read |
| Ikebuchi et al. | Coq | 2022, dormant | coroutines to state machines with equivalence proof | same intent as `plan!` | proof shape | read |
| agda-stdlib `Data.Container.FreeMonad` (and `Indexed`) | Agda | active | containers, free monad, W and M types | same | adopt | read |
| McBride, Totally Free | Agda | 2015 | `General` free monad; recursion as request | same (plans with `call!`) | cite | read |
| Hazel / Maze / Tes | Coq, Iris | 2021–2022 | handler logics; one-shot vs multi-shot; async library | analogy | learn | read (thesis) |
| blaze | Rocq, Iris | 2026 | relational logic; async/await refinement | analogy | learn | read |
| Affect | Coq, Iris | 2025 | affine types for one-shot continuations | analogy (affine crate) | learn | read |
| AEff (Ahman, Pretnar) | Agda | 2021; repo 2023-07-24 | calculus of signals and interrupts; progress and preservation for computations and processes | analogy (async answers) | learn | read |
| Higher-order AEff | Agda | repo 2023-06-28 | reinstallable interrupt handlers, process spawning | analogy | learn | read (README) |
| Hefty algebras | Agda | 2023; repo 2023-08-21 | free monad effects plus higher-order elaboration; postulates extensionality | analogy | learn | read (README, grep) |
| cslib `FreeM`, `PFunctor.FreeM` | Lean 4 | active (2026-11-19) | freer monad with lawful instances and universal property; polynomial version avoiding a universe bump | same (plan) | cite | read |
| sinhp/Poly | Lean 4 | 2026-07-10 | polynomial functors in LCCCs; many items unchecked in README | background | none | read |
| ISTA-PLV/coinductive | Lean 4 | active | coinductive types via polynomial functors; itrees | background | none | read |
| Isabelle ITrees | Isabelle/HOL | active | itrees for reactive systems | background | none | read |
| Agda itree page (Prieto-Cubides) | Agda | undated | definitions; laws postulated; type-in-type | background | none | read |
| Poly book code examples | Agda | 2024-07-17 | 345 lines, `--type-in-type`, lenses and `Dyn` | background | none | read |
| Niu, Spivak, Poly book | none | 2024 | Yoneda for Poly; Moore machines; lenses | source of the statements | cite | read (LaTeX source headings; PolyFun page cites) |
| Parallel Algebraic Effect Handlers | none (paper proofs) | 2024 | `for` loops and a `traverse` handler clause; preservation and progress; no determinism theorem; laws left as future work | special (`each!`) | cite as open | read |
| Verdi, sequence-number transformer | Coq | repo 2026-01-27 | wrap handlers with sequence numbers; drop already-seen numbers; simulation back to the original system | special (exactly-once half of the adapter) | proof idea | read (`SeqNum.v`, lemma names) |
| Hosabettu, Srivas, Gopalakrishnan | not named on page | 1999 | processor with reorder buffer; completion functions build the abstraction map | analogy (in-order adapter) | proof technique | read (abstract page) |
| Lee, Kang, out-of-order multiprocessor | Rocq | 2026 | out-of-order core refines an in-order spec; two-step refinement | analogy | technique | read (abstract) |
| Paulin-Mohring, Kahn networks | Coq 8.1 | 2007 | streams with silent steps as a cpo; networks as fixpoints of continuous functions; sieve example | analogy (determinism by continuity) | learn | read |
| Musketeer / Angelic / MiniDet | Rocq, Iris | 2025 | schedule-independent safety; verify one sequential order; affine type system for internal determinism | analogy (one answer on every schedule) | learn | read (abstract) |
| Durable Functions semantics | none stated | 2021 | record-replay execution model proved equivalent to a fault-free model | special (replay) | cite | read (abstract page) |
| Koskela, staged reduction for durable workflows | Lean 4 | 2026 draft | fixed-topology kernel; disjoint-key commutativity; recovery normalisation. Explicitly does not prove replay determinism. Unreviewed; author's claims unchecked | analogy | none | read |
| Huang, Yallop, defunctionalization with dependent types | not stated in abstract | 2023 | soundness and type preservation of the translation | background (defunctionalized state) | cite | read (abstract) |
| Bahr, Hutton, Calculating Correct Compilers | Coq | 2015; repo 2023-12-11 | compilers and first-order machines derived with proofs | analogy (machine derived from direct style) | method | read (README) |
| CQS | Coq, Iris | 2023 | abortable, fair synchronisation primitives | analogy (cancellation) | learn | read (abstract) |
| Securing Asynchronous Exceptions | Agda | about 2020 | `throwTo`, `mask`; noninterference theorem, about 3,000 lines | analogy (cancellation semantics) | learn | read |
| Oxide RFD 400 | none | 2025 | prose definitions of cancel safety (local) and cancel correctness (global); states there is no systematic language support | definitions only | wording | read |
| Drodt, formal semantics for Rust source | not stated | 2026 | trace semantics extended to async and Tokio | background | none | read (abstract) |
| Iris-WasmFX | Rocq, Iris | 2026 | stack switching by handlers; coroutine and generator case studies | background | none | read |
| Actris 2.0 | Coq, Iris | 2020 | session-type-like protocols in separation logic; subprotocols exploiting asynchrony | analogy (protocol) | learn | read (abstract) |
| Gomes et al., CRDTs | Isabelle/HOL | 2017 | convergence theorems for three CRDTs under an axiomatic network | analogy (order-insensitive logic) | learn | read (abstract) |
| Coordination-free consistency model (CALM) | not stated | 2025 | definitions and a CALM proof | background | none | read (abstract) |
| Selective functors, Coq | Coq | repo 2020-03-12 | laws for instances; free rigid selective functor; relies on three admitted parametricity theorems | background | none | read (README) |
| Hancock, Hyvernat, interaction structures | none stated | 2006/2009 | interfaces as interaction structures; simulations as components | same idea as protocol and world, older name | cite | read (abstract) |
| Kami | Coq | active (2026-09-16) | hardware modules and refinement | no reorder-buffer file found by grep | none | read (grep only) |
| agda-categories | Agda | active (2026-11-08) | Yoneda, CoYoneda; no Poly, lens, premonoidal or Freyd modules by filename | background | Yoneda only | read (file listing) |
| agda/cubical containers | Cubical Agda | active (2026-11-19) | containers closed under least and greatest fixed points | background | optional | read (file headers) |
| Aberlé, Spivak, Polynomial Universes in HoTT | Agda **[snippet]** | 2024 | polynomial functors in HoTT, distributive laws | background | none | read (abstract; prover not confirmed) |
| Capriotti, Kaposi, Free Applicative Functors | unknown | 2014 | free applicative | background | none | snippet |
| Rivas, Jaskelioff, Notions of Computation as Monoids | unknown | 2014 | monads, applicatives, arrows as monoids | background | none | snippet |
| Abel, Adelsberger, Setzer, Interactive Programming in Agda | Agda | 2017 | objects and IO as coalgebras of interfaces | same idea, older name | cite | snippet |
| Jung, "A Formal Look at Pinning" | informal | 2018 | model of pinned types | background | none | snippet |
| Ramalingam, Vaswani, Fault Tolerance via Idempotence | unknown | 2013 | idempotence for exactly-once | background | none | snippet |
| LVars / LVish (Kuper et al.) | paper proofs, I believe | 2013–2014 | determinism from monotone writes | analogy | none | snippet + recall |
| Bauer–Pretnar Eff; Koka; Frank; Helium; Effekt | various | — | type soundness of handler calculi; some Coq | background | none | recall |
| Burch–Dill flushing; Sawada–Hunt | — | 1990s | pipeline and out-of-order correctness by abstraction maps | analogy | technique | recall |
| Führmann; Power–Robinson premonoidal categories | none found mechanized | — | central, copyable, discardable effects | analogy (query) | wording | recall |
| Concurrent Kleene algebra, KAT | Isabelle AFP, Coq | — | algebra of programs | weak | none | recall |

## 4. Per design piece: best prior formal treatment

**Protocol and world.**
* Protocol = polynomial functor / container: PolyFun `PFunctor`; Aberlé `Poly`; agda-stdlib `Container` **[read]**. Older name: interaction structure (Hancock, Hyvernat) **[read: abstract]**.
* World = handler `P → m`; a mock is another handler. Free monad universal property: cslib `FreeM.liftM_unique` **[read: docstring]**.
* The Rust wall "an answer's type depends on the question" does not exist here: `B : A → Set` is exactly that dependency **[mine]**.

**Plans.**
* Sequential reading: free monad on the protocol (stdlib `_⋆_`, Aberlé `Free`, PolyFun `FreeM`) **[read]**.
* Recursion by `call!`: McBride's `General` **[read]**.
* Independent asks together: Aberlé's `∥` and `bothProg`; PolyFun `FreeM.parallel`; Program Adverbs' parallel adverb **[read]**.
* `each!`: the `for` / `traverse` clause of Parallel Algebraic Effect Handlers, paper proofs only, no determinism theorem **[read]**.

**In-order adapter.**
* No mechanized software treatment found.
* Exactly-once by sequence numbers: Verdi `SeqNum.v` tracks seen numbers per sender and drops repeats; `SeqNumCorrect.v` relates the wrapped system back to the original **[read: definitions and lemma names; proofs not studied]**. It does not restore order.
* Order by a reorder buffer: hardware proofs. The completion-functions method defines, for each unfinished instruction, its effect when it completes, and builds the abstraction map from those **[read: abstract page]**. Transfer **[mine, analogy]**: the abstraction of an adapter state is "the fold over answers already given, then over buffered answers in number order".

**Query / command.**
* No mechanized treatment of a commuting/ordered tag with barriers found.
* Nearest: commutativity as an added equation (Program Adverbs); independence diamond for events of distinct components (PolyFun); the PolyFun counterexample showing interchange fails without a commutativity discipline **[read]**.
* Categorical name: central morphisms of a premonoidal category **[recall]**. A Lean Zulip thread on premonoidal categories exists **[snippet]**; agda-categories has no such module by filename **[read]**.

**Race and replay.**
* Race as choice: choice trees (Rocq; Agda version by Bahr and Hutton) **[read]**.
* Replay: Durable Functions proves a record-replay execution model equivalent to the fault-free one; mechanization not stated **[read: abstract page]**. PolyFun has replay trees and a handler-hint theorem, built for cryptographic rewinding, a different purpose **[read: docstrings]**.
* Divergence detection on replay: nothing found.

**Defunctionalized state.**
* Ikebuchi et al. (Coq): per-program equivalence proof, some admits in the artifact **[read]**.
* Bahr and Hutton's calculation method: first-order machines derived together with their proofs, Coq and Agda **[read: READMEs]**.
* PolyFun `DynComputation`: machine and free program related by `Implements` **[read: docstring]**.
* Rust's own coroutine transform: no correctness proof found.

**Cancellation.**
* No formal statement of "cancelling an orphaned query is safe" found.
* Nearest: CQS (abortable primitives, Iris); asynchronous exceptions in Agda (for noninterference); AEff interrupts **[read]**. Informal definitions: Oxide RFD 400 **[read]**.

**Contracts lattice.**
* Not found as a lattice of machine contracts.
* Pieces: order-insensitivity as CRDT convergence (Isabelle) and CALM; schedule-independent safety (Musketeer); finiteness as well-founded versus coinductive trees (PolyFun's `FreeM` / `Resumption` / `ITree` split, with the well-founded fragment characterised) **[read: abstracts and guide]**.

## 5. Recommendations for the Agda effort

**Encoding.**
1. Use containers: `Poly = Σ Set (λ A → A → Set)`, from agda-stdlib `Data.Container`, with `--without-K --safe`. This is Aberlé's encoding and PolyFun's.
2. Define plans as the inductive free monad (`Data.Container.FreeMonad._⋆_`). Plans have no loops, so no coinduction and no silent steps are needed for the core. Do not start from itrees.
3. Model recursion by `call!` as McBride does: a request for the plan itself, interpreted by fuel first. Bring in `Delay` only for the `endless` clause.
4. Model machines as coalgebras `S → ⟦ P ⟧ S` and prove once that this is a lens `S·y^S → P`. It is a few lines; cite Niu and Spivak chapter 4 and PolyFun `Dynamical/Basic.lean`.
5. For state-dependent protocols (a port that may only receive answers to its own requests; open item 1 of the design), use `Data.Container.Indexed` and its free monad.

**Cite, do not redo.**
* Yoneda for Poly, and lens = natural transformation: Niu and Spivak; mechanized in PolyFun `Lens/Yoneda.lean`.
* Free monad universal property and laws: cslib `FreeM`; PolyFun.
* Parallel sum is symmetric monoidal; lockstep parallel respects its structure maps: Aberlé Appendix A; PolyFun `Parallel.lean`, `Free/Parallel.lean`.
* Independent events commute: PolyFun `Independence.diamond`.
* Monad and parallel laws for trees with choice: Bahr and Hutton's Agda.
* Recursion as request with fuel and delay semantics: McBride.

**Prove, because I found no one who has.**
* `ordered-is-fold-in-asking-order`. Use an abstraction map in the completion-function style; state exactly-once and order as two lemmas (Verdi's split).
* `Ordered.NoFeedback.map-async-is-map`.
* The interchange law with its hypothesis: lockstep parallel commutes with handler composition **when the handlers of the two sides commute**. PolyFun records that the unrestricted law is false; state the hypothesis as the meaning of `query`.
* `command` as barrier: the handler order for a joint request is fixed (PolyFun's `parallelSeq` does exactly this and claims nothing more).
* `first!` needs a log: a plan with a choice node is a function of an oracle; replay is the handler that reads the oracle from the log; divergence is a mismatch of request against log entry.
* Cancellation: an orphaned request may be dropped when its handler does not change the world state and the consumer's contract accepts every prefix.

**Pitfalls others hit.**
* Positivity: `μ (C ⋆C X)` is rejected by Agda's positivity checker; stdlib defines the free monad directly (issue #693) **[read]**.
* `--safe` and coinduction: Bahr and Hutton's Agda uses `--sized-types` and a postulate; the Agda itree page uses `--type-in-type`, `NO_POSITIVITY_CHECK`, `TERMINATING` and postulated laws **[read]**. `--guardedness` alone is what Aberlé uses **[read]**. Sized types are not allowed under `--safe` in recent Agda **[recall]**.
* Extensionality: equality of plans means equality of continuations. McBride and the hefty-algebras artifact postulate extensionality **[read]**. Under `--safe --without-K`, use pointwise equality (stdlib `Data.Container.Relation.Binary.Pointwise` exists **[read: file listing]**) or move to Cubical Agda, whose library has containers closed under both fixed points **[read]**.
* UIP: the Rocq itree library needs UIP to invert `Vis` nodes because events are indexed by a type **[read]**. A container keeps the answer type as a function of the request, which is how PolyFun models events; I expect this removes the need **[mine]**.
* Universes: a freer monad over `F : Type → Type` stores the intermediate type and bumps the universe; the polynomial version does not (cslib note) **[read]**. CTrees turn universe checking off in places **[read]**.
* Silent steps: itree equivalence is "up to taus", and every law is then stated up to weak bisimulation. PolyFun keeps three models apart (well-founded, resumption without silent steps, itree) and says the bridges are equivalences or embeddings, not definitional equalities **[read]**. Keep the inductive core tau-free.
* Parallel composition is not bifunctorial in general (PolyFun counterexample) **[read]**.
* Dormant artifacts: Ikebuchi et al. needs Coq 8.9.1 and has admits; Program Adverbs needs impredicative `Set` **[read]**.

## 6. Not found, not checked

* Could not open: https://gitlab.inria.fr/cambium/hazel, https://gitlab.mpi-sws.org/iris/actris, https://gitlab.mpi-sws.org/iris/lambda-rust (proxy refused); HAL pages for the Kahn-networks record and the new choice-trees paper hal-05154458 (bot protection). I read the Kahn paper from the author's page instead, and Hazel from the thesis.
* GitHub API was unavailable; repo dates come from shallow clones, so I did not see issue or PR activity.
* Searches that found no mechanized work:
  * Haxl itself (only the Program Adverbs example).
  * A reorder buffer or in-order delivery proof for software effect handlers.
  * Correctness of Rust's async/coroutine state-machine transform; a formal model of cancel safety for Rust futures.
  * A structured-concurrency calculus with a mechanized cancellation semantics.
  * Premonoidal or Freyd categories in Agda, Coq or Lean (one Zulip thread seen, not read).
  * A mechanized CALM theorem; mechanized LVars determinism (not confirmed either way).
  * Clojure core.async `go` correctness.
  * An Agda library for the category Poly beyond Aberlé's papers and the 345-line book examples.
  * Any use of Yoneda on Poly for defunctionalization specifically. PolyFun proves Yoneda for Poly; I saw no source connecting it to defunctionalization.
* Read only as abstract or README, not in depth: Actris, CQS, Musketeer, GITrees, Program Logics à la Carte, Gomes et al., Huang and Yallop, Lee and Kang, Drodt, Durable Functions (whether its proofs are mechanized is not stated on the page).
* PolyFun is large (I read the README, one guide, and about ten module docstrings). A claim that it lacks a query/command tag, a reorder buffer, or cancellation rests on file names and those docstrings.
* Not searched: Idris 2 effect libraries; Lean 4 `do`-notation and `Std.Do`; Twelf formalization of Eff; Frank; Helium beyond a search listing.

## 7. Sources

Read (fetched or cloned):

* PolyFun: https://github.com/Verified-zkEVM/PolyFun (fork listing: https://github.com/lalalune/polyfun)
* Aberlé, Compositional Program Verification with Polynomial Functors in Dependent Type Theory: https://arxiv.org/abs/2604.01303
* Interaction Trees repo: https://github.com/DeepSpec/InteractionTrees ; paper: https://arxiv.org/abs/1906.00046
* Choice Trees repo: https://github.com/vellvm/ctrees ; paper: https://arxiv.org/abs/2211.06863
* Calculating Compilers for Concurrency: https://github.com/pa-ba/calculating-compilers-for-concurrency
* Calculating Correct Compilers: https://github.com/pa-ba/calc-comp
* Program Adverbs and Tlön Embeddings: https://arxiv.org/abs/2207.05227 ; https://github.com/lastland/ProgramAdverbs
* There is No Fork (abstract): https://simonmar.github.io/bib/nofork-2014_abstract.html
* Certifying Derivation of State Machines from Coroutines: https://adam.chlipala.net/papers/CoroutinesPOPL22 ; https://github.com/mit-plv/certifying-derivation-of-state-machines-from-coroutines
* Agda standard library: https://github.com/agda/agda-stdlib
* agda-categories: https://github.com/agda/agda-categories
* Cubical Agda library: https://github.com/agda/cubical
* McBride, Turing-Completeness Totally Free: https://personal.cis.strath.ac.uk/conor.mcbride/TotallyFree.pdf
* de Vilhena, thesis (Hazel, Maze, Tes): https://devilhena-paulo.github.io/thesis/de-vilhena-thesis.pdf
* A Relational Separation Logic for Effect Handlers (blaze): https://iris-project.org/pdfs/2026-popl-blaze.pdf
* Affect: https://iris-project.org/pdfs/2025-popl-affect.pdf ; https://github.com/ovanr/affect
* Asynchronous Effects: https://arxiv.org/abs/2003.02110 ; https://github.com/danelahman/aeff-agda ; https://github.com/danelahman/higher-order-aeff-agda
* Hefty Algebras artifact: https://github.com/heft-lang/POPL2023
* cslib: https://github.com/leanprover/cslib
* sinhp/Poly: https://github.com/sinhp/Poly
* ISTA-PLV coinductive: https://github.com/ISTA-PLV/coinductive ; https://reservoir.lean-lang.org/@ISTA-PLV/Coinductive
* Isabelle interaction trees: https://github.com/isabelle-utp/interaction-trees
* Agda itree page: https://jonaprieto.github.io/plt/Foundation/InteractionTrees.html
* Poly book source and code examples: https://github.com/ToposInstitute/poly
* Parallel Algebraic Effect Handlers: https://xnning.github.io/papers/icfp24parallel.pdf
* Verdi: https://github.com/uwplse/verdi
* Hosabettu, Srivas, Gopalakrishnan, reorder buffer proof: https://www.csl.sri.com/papers/cav99/
* Lee, Kang, out-of-order multiprocessor: https://arxiv.org/abs/2607.18727
* Paulin-Mohring, Kahn networks in Coq: https://www.lri.fr/~paulin/PUBLIS/paulin07kahn.pdf
* Program Logics for Exploiting Internal Determinism: https://arxiv.org/abs/2511.23283
* Durable Functions: Semantics for Stateful Serverless: https://www.microsoft.com/en-us/research/publication/durable-functions-semantics-for-stateful-serverless/
* Koskela, Staged Reduction for Durable Workflow Execution (draft): https://digimuoto.github.io/cortex/Publications/Paper-1-staged-reduction/manuscript/
* Defunctionalization with Dependent Types: https://arxiv.org/abs/2304.04574
* CQS: https://arxiv.org/abs/2111.12682
* Securing Asynchronous Exceptions: https://webspace.science.uu.nl/~4110161/pubs/asynch-mac.pdf
* Oxide RFD 400: https://rfd.shared.oxide.computer/rfd/400
* Drodt, A Complete, Formal Semantics for Rust Source Code: https://arxiv.org/abs/2610.06003
* Iris-WasmFX: https://iris-project.org/pdfs/2026-pldi-iriswasmfx.pdf
* Actris 2.0: https://arxiv.org/abs/2010.15030
* Gomes et al., Verifying Strong Eventual Consistency: https://arxiv.org/abs/1707.01747
* A Preliminary Model of Coordination-free Consistency: https://arxiv.org/abs/2504.01141
* Program Logics à la Carte: https://research-explorer.ista.ac.at/record/21052
* Guarded Interaction Trees: https://github.com/logsem/gitrees ; https://arxiv.org/abs/2512.11577
* Vellvm: https://github.com/vellvm/vellvm
* Selective functors in Coq: https://github.com/tuura/selective-theory-coq
* Kami: https://github.com/mit-plv/kami
* Hancock, Hyvernat, Programming interfaces and basic topology: https://arxiv.org/abs/0905.4063
* Aberlé, Spivak, Polynomial Universes in Homotopy Type Theory: https://arxiv.org/abs/2409.19176
* Spivak, Interactions that reshape the interfaces of the interacting parties (not mechanized): https://arxiv.org/abs/2602.17917

Seen in search listings only:

* Free Applicative Functors: https://arxiv.org/abs/1403.0749
* Notions of Computation as Monoids: https://arxiv.org/abs/1406.4823
* Interactive Programming in Agda: https://www.cse.chalmers.se/~abela/ooAgda.pdf
* A Formal Look at Pinning: https://internals.rust-lang.org/t/a-formal-look-at-pinning/7236
* Fault Tolerance via Idempotence: https://microsoft.com/en-us/research/wp-content/uploads/2016/02/popl38-ramalingam.pdf
* LVish: https://www.cl.cam.ac.uk/~nk480/lvish-popl.pdf
* Mathlib Zulip, premonoidal categories: https://leanprover-community.github.io/archive/stream/287929-mathlib4/topic/Premonoidal.20categories.html
* HITrees: https://arxiv.org/abs/2510.14558
