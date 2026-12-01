# Prior work, read properly: Poly, PolyFun, Aberlé, interaction structures, and the Yoneda question

Written 2026-11-20. Follows `PRIOR-WORK.md` (used as a list of leads only) and corrects it.
Design read from `effects-design.md`, `effects-ports-report.md`, `plan-macro-report.md`;
the Agda effort read from the headers and signatures of `Base`, `Poly`, `Defun`, `Plans`,
`Spine`, `Ordered`, `Race`, `Cancel`.

Marks:

* **[read]** fetched today and read in context. For cloned repos this means the file text itself.
* **[read-f]** not read from the source text, but through a retrieval step that returns a
  summary of a page rather than the page itself. In the first version of this file every arXiv
  paper carried this mark; the PDFs and TeX sources were later downloaded and read, and those
  are now **[read]**. That retrieval step had introduced real errors, corrected in section 0.4.
  Eight sources remain **[read-f]** because they were not reachable at the time of writing;
  they are named in section 8. Treat what rests on them as probably right, not certain.
* **[mine]** my inference. No source states it.
* **[recall]** memory, not checked today.

## 0. The answers

### 0.1 The Yoneda question in five lines

1. **Theorem, and exactly Yoneda for Poly:** "a machine is a lens". `S → ⟦P⟧S` is `Π_{s:S} P(S)`, which
   is `Π_{s:S} Poly(y^S, P)` by Yoneda, which is `Poly(S·y^S, P)` because `S·y^S` is a coproduct of
   representables. One suspended ask with its continuation into `X`, `(r, k) ∈ ⟦P⟧X`, is likewise a
   lens `y^X → P`. Sources: Niu–Spivak Lemma 1.10, the exercise after Def. 3.1, Prop. 3.6; PolyFun
   `Lens.fromPurePowerEquiv`, `Lens.equivPiObj`; already in `Poly.agda` (`Poly.yoneda-lens-to`,
   `Poly.yoneda-lens-from`, `Poly.yoneda-lens-to-from`, `Poly.yoneda-lens-from-to`,
   `Poly.Moore.moore-to`, `Poly.Moore.moore-from`, `Poly.Moore.moore-from-to`,
   `Poly.Moore.moore-to-from`).
2. **Not Yoneda:** "a continuation `Answer r → Plan` is determined by its values" is the definition of
   a function (function extensionality). The Yoneda statement is about *natural families*:
   `∀X. (A → X) → P X ≅ P A`, with naturality as a hypothesis (`Poly.yoneda-nat`,
   `Poly.only-apply`).
3. **Theorem, but about the shape of `Plan`, not about data state:** the protocol polynomial is the
   left Kan extension of the request signature `E : |Set| → Set` along `|Set| ↪ Set`,
   `(Lan E) X = Σ_A E A × (A → X)`, and `Freer E = Free (Lan E)`. The co-Yoneda *lemma* proper only
   says this changes nothing when `E` is already a functor.
4. **False as an instance; a different thing:** defunctionalization is none of Yoneda, co-Yoneda, or a
   Kan extension. Closure conversion *is* co-Yoneda (an isomorphism onto a hidden environment type).
   Defunctionalization replaces the hidden type by one chosen finite sum of environments with
   `apply`. Its map to the function space is neither injective nor surjective, so it is not even a
   weak exponential; nLab says only that it resembles one. Reynolds calls the representations
   "correct, but not unique". Its correctness is a simulation, not an isomorphism.
5. **In Poly terms:** the defunctionalized plan is a *choice of coalgebra* `(Code × Env) → A + ⟦P⟧(Code × Env)`
   with a coalgebra map `decode` into the canonical one `Free P A` (state = rest of the term). The
   universal property used is "simulation implies equal behaviour" (terminal coalgebra), which is
   PolyFun's `implements_of_isSimulation` and `Defun.code-simulates`. Yoneda enters only in
   calling that coalgebra a lens.

The owner's conjecture is right for the machine half and wrong for the defunctionalization half.
Section 6 writes the argument out.

**Status after direct reading: confirmed, with line 4 corrected.** The sentence that decides each line:

| line | decided by | mark |
|---|---|---|
| 1 | Niu–Spivak, proof of `prop.lens-prod-sum`: "Applying … (i.e. the Yoneda lemma)" to `Π_i Poly(y^{p[i]}, q)`. Spivak 2020, Prop. 3.1: Moore machines, `B·y^A`-coalgebras and maps `S·y^S → B·y^A` "are equivalent". Caveat: Spivak's "Learners' Languages" proves the same identification (Prop. 2.11) "by direct calculation", with no appeal to Yoneda. So "instance of Yoneda" is the book's proof, not the only proof. | [read] |
| 2 | Boisseau–Gibbons §3.4: `Yo f a = ∀r. (a → r) → f r`, and the CPS case is "this special case of the Yoneda Lemma" at `f = Id`. The statement is about a polymorphic `r`; a plan's continuation has no such `r`. That last step is **[mine]**. | [read] |
| 3 | `Data.Functor.Coyoneda`: if `f` is not a functor, `Coyoneda f` is the left Kan extension "along the inclusion functor from the discrete subcategory", and the lemma proper is "`Coyoneda f` is naturally isomorphic to `f`" for a functor `f`. Boisseau–Gibbons: "Even if f is not a functor, CoYo f is". | [read] |
| 4 | Reynolds §8: the functions were replaced "by representations that were correct, but not unique". nLab: `Defun(A,B)` "violates both existence and uniqueness in the universal property". Boisseau–Gibbons §3.4: closure conversion of `a → b` is `a → CoYo Id b`. | [read] |
| 5 | PolyFun `implements_of_isSimulation` (signature in 1.4). That this is what defunctionalization amounts to in Poly is **[mine]**; no source says it. | [read] / [mine] |

### 0.2 The PolyFun counterexample in plain words

Take one interface `Step` whose operations are `true` and `false`, each answered by a unit. A handler
turns each operation into a small program over `Step`.

* First layer, left side: every operation becomes "do `false`, then do `true`".
* First layer, right side: every operation becomes "do `false`".
* Second layer, left side: `false` becomes *nothing* (it is erased); `true` stays `true`.
* Second layer, right side: every operation becomes "do `false`".

Run the joint request "`false` on the left and `false` on the right" two ways.

* **Parallelize, then compose.** The first layer in lockstep gives: joint step (`false`, `false`), then
  a left-only `true`. The second layer rewrites the joint step: its left half is erased, its right half
  becomes `false`. Result: a **right-only `false`**, then a left-only `true`.
* **Compose, then parallelize.** Left composite: "`false`, `true`" with `false` erased is just `true`.
  Right composite: `false`. In lockstep: one **joint step (`true`, `false`)**.

The two programs start with different constructors, so they are different terms.

* **The law that fails:** interchange (bifunctoriality of `∥` on the Kleisli category of the free
  monad): `(g₁ ∥ g₂) ∘ (f₁ ∥ f₂) = (g₁ ∘ f₁) ∥ (g₂ ∘ f₂)`. Identities are preserved
  (`Handler.parallel_id`); composition is not (`handler_parallel_comp_fails`).
* **Why:** lockstep pairs the n-th left operation with the n-th right operation. A handler that maps
  one operation to zero or several shifts the pairing. No state and no non-commuting effect is
  involved; the two sides differ only in *which operations are simultaneous*.
* **Where it does hold, proved in PolyFun:**
  * for handlers that come from lenses (one operation to one operation):
    `Lens.parallelSumMap_comp_parallelSumMap`;
  * after running against two responders with *separate* state: `Responder.runFree_parallel` (a
    lockstep run equals the pair of the two runs, final states included) and `reindex_parallel`.
* **Where it would hold, not proved anywhere I read [mine]:** after interpretation into one monad in
  which every left action commutes with every right action (PolyFun has the predicate,
  `ActionsCommute`, in another layer). In the example the two sides are "right `false`; left `true`"
  and "(`true`, `false`) together", which such a monad cannot tell apart.

### 0.3 Corrections to the first survey

| # | `PRIOR-WORK.md` said | What the sources say |
|---|---|---|
| 1 | PolyFun has no query/command tag; rests on file names | Confirmed for a *tag*, a sequence number, a reorder buffer, a barrier, confluence (grep, section 1.9). **Missed:** PolyFun has a commutativity discipline with a schedule-independence theorem, in `Interaction/TwoParty`: `ActionsCommute`, `SlotsCommute`, `runWith_focalFirst_eq_counterpartFirst`, `LawfulCommMonad`. |
| 2 | "`Independence.lean`: independent frontier events commute (`diamond`)" | True, but it is a statement about *syntax*: the residual `Spec` is the same either way. There is no world, state or effect in it. `Trace.Equiv` is defined; the only theorem about it is `length_eq`. |
| 3 | The counterexample "is the formal reason the design needs the `query` tag" **[mine]** | Overstated. The counterexample has no state. It shows that lockstep alignment is not stable under handlers that change the number of operations. The formal reason for the tag is the mislabelled counter (`Plans.Mislabelled`). The counterexample is the reason to state interchange *after* interpretation, not on terms. |
| 4 | "Cite, do not redo: parallel sum is symmetric monoidal: Aberlé Appendix A" | Aberlé asserts it without proof. PolyFun proves it (functoriality, braiding, pentagon, hexagon, triangle). Cite PolyFun. |
| 5 | Aberlé's `∥` and `bothProg` are "definitions" in Appendix A | Confirmed, and they are **not in the Appendix D listing** (0 occurrences of `||` there). **Retracted:** the first version of this file said the joint-call answer type was printed as `B a ∨ D c`. That was an error of the fetch tool, repeated in two fetches. The paper prints `B a × D c`, consistent with `bothProg` and with PolyFun. |
| 6 | "a machine is a coalgebra, equivalently a lens out of `S·y^S`" as one object | Three different objects were merged. Aberlé's "Mealy machine" is the design's **world**, not its logic. The crate's logic machine `step : S → T → S × List R` is a responder for the *dual* interface `T·y^{List R}`. The plan-as-machine is a coalgebra of `P + A`. See section 5.1. |
| 7 | Niu–Spivak "read (LaTeX source headings; PolyFun page cites)" | Neither the book source (commit f9d60e9) nor the arXiv edition (v2, 372 pages) uses the word "Mealy" or has a free monad (grep, section 3). "Yoneda for Poly" is the ordinary Yoneda lemma on `Set^Set` plus Exercise 3.2. The uniqueness half of the proof of Thm. 8.45 (cofree comonoid) ends in a `**` placeholder in both. |
| 8 | PolyFun axioms: "one module documents an explicit `Classical.choice` use" | The committed baseline is only `{"sorry": [], "nonstandard": []}`; it allows `propext`, `Classical.choice`, `Quot.sound` everywhere and records no per-theorem footprint. The explicit use I found is `Classical.choose` in `Dynamical/Refinement.lean` (`matchDir`). |
| 9 | Hancock–Hyvernat: prover "none stated" | The paper says its definitions and proofs were checked in Agda, scripts on Hyvernat's page (p. 5) **[read]**. |
| 10 | "Any use of Yoneda on Poly for defunctionalization: not found" | Still true. But the neighbouring literature exists and is precise, and one item is refereed: Boisseau and Gibbons (ICFP 2018, §3.4) state CPS = Yoneda at `Id` and closure conversion = co-Yoneda at `Id`, citing New 2017 and Stay 2008. nLab compares the defunctionalized type to a weak internal hom. Section 6. |
| 11 | "PolyFun's `parallelSeq` does exactly this [the command barrier]" | `parallelSeq` fixes left-before-right for one joint request. It is not a barrier across a group and no theorem is attached to it. |

### 0.4 What changed on direct reading

Downloaded and read as text: Aberlé (TeX source tarball and
PDF, all 28 pages), Libkind–Spivak (TeX source: introduction, sections 2 and 3, and the first two
applications in full; appendices by statement), Spivak 2020, "Learners' Languages", Spivak 2026
(numbered statements and the passages used), Hancock–Hyvernat (definitions 4–13, propositions 3–9,
the client/server pages; 55 pages, about a third read line by line), Setzer–Hancock's Dagstuhl
paper (sections 1–4), Reynolds (sections 6–8), Hinze (introduction, section list, 6.3, 7.3,
conclusion), Gibbons, Huang–Yallop (statements), the nLab page (whole), the `Coyoneda` module
header (whole), and one new source, Boisseau–Gibbons.

Errors of the fetch tool, now corrected in this file:

| # | first version said (from the fetch tool) | the text says |
|---|---|---|
| 1 | Aberlé prints the joint-call answer type as `B a ∨ D c`; "two fetches agree" | `_||_ (A , B) (C , D) .snd (both a c) = B a × D c`. No inconsistency. My "defect" was false. |
| 2 | Aberlé's `||Dep` is "referenced, not defined" | It is defined in full in Appendix A (seven clauses). |
| 3 | `_mealy⊕_` is printed with a missing argument | `_mealy⊕_ : {p q : Poly} → Mealy p → Mealy q → Mealy (p ⊕ q)` in both §4.1 and Appendix D. No typo. |
| 4 | the `prog→mealy` and `mealy⊕` displays are missing from §4.1 | Both are in §4.1. |
| 5 | Aberlé: page numbers unknown | 28 pages: body 1–12, references 13, A 13–17, B 17, C 18–20, D 20–28. |
| 6 | Aberlé: "Moore machines not mentioned", Mealy uncited | True that Moore is absent. But Definition 4.1 cites "Niu and Spivak 2024, Ch. 4; Myers 2022" for Mealy machines, although the book source I read never uses the word. |
| 7 | Libkind–Spivak numbering: Def. 2.2, Thm. 2.10, Cor. 2.11 | Def. 2.3 (free monad), Thm. 2.11 (adjunction), Cor. 2.12; `m_p ≅ y + p ◁ m_p` is stated in the text after Cor. 2.12. Thm. 3.2, Prop. 3.3, Thm. 3.4, Prop. C.1 were right. |
| 8 | Hancock–Hyvernat `w*` has constructors `EXIT`, `CALL(a, f)` | `exit` and `call(a, f)`; responses `nil`, `cons(d, d′)`. The paper itself calls an element of `D*(s, p)` a "run, log, trace, or history". |
| 9 | Hancock–Setzer "world ⟨C, R⟩" as the current name | The 2005 paper renames it: `Interface_nondep := (C : Set) × (R : C → Set)`, and says "interface" is now preferred over "world". |
| 10 | nLab: the defunctionalized type "is" a weak internal hom (my wording) | nLab says the *solution-set coproduct* is a weak internal hom and that it is "strongly reminiscent" of `Defun(A,B)`. It asserts no identity, and `Defun` fails existence, so it is not weakly universal. Line 4 of the Yoneda answer is corrected. |
| 11 | "no refereed source" connects closure conversion or CPS to Yoneda | Boisseau and Gibbons, "What You Needa Know about Yoneda" (ICFP 2018), §3.4, does, in one paragraph each. |
| 12 | closure type quoted as `∃Γ. Γ × (Γ × A → B)` (New, via the fetch tool) | Boisseau–Gibbons report New's result as: closure conversion of `a → b` yields `a → ∃e. e × (e → b)`, that is `a → CoYo Id b`. New's post itself is still unread; I now quote the refereed form. |
| 13 | Reynolds: "defunctionalization and continuations commute, left to the reader" (fetch tool; not used in the report) | Not found in the text. What §8 does say, and what matters: the representations chosen were "correct, but not unique". |

What direct reading confirmed without change: Aberlé's flags, the absence of postulates, the absence
of any code link (the source tarball holds only `paper-eptcs.tex` and `eptcs.cls`; no Agda file),
that Section 7 is assertion only, that interchange for `||Prog` is never stated, that Appendix A's
code is not in the Appendix D listing; the Spivak statements and numbers; Hancock–Hyvernat's
definition and proposition numbers; Hinze's statements; nLab's two failures of the universal
property; the `Coyoneda` documentation.

One addition from Setzer–Hancock 2005 that the fetch tool had not surfaced, and which states the
plan/world duality of section 5 outright: client-side programs are the coalgebra of
`F(X) = (c : C) × ((r : R(c)) → X)`, server-side programs of `F(X) = (c : C) → ((r : R(c)) × X)`.

---

## 1. PolyFun (Lean 4)

https://github.com/Verified-zkEVM/PolyFun, commit `77731620cd0747a165b02372dcba649eb6b08d49`
(2026-11-18), `leanprover/lean4:v4.36.0`. 525 Lean files, 145,557 lines under `PolyFun/`.

### 1.0 What I read

**Every line [read]:** `PFunctor/Lens/Yoneda.lean` (188), `PFunctor/Dynamical/Basic.lean` (335),
`PFunctor/Free/Parallel.lean` (703), `PolyFunTest/PFunctor/ParallelFree.lean` (296),
`PFunctor/Handler.lean` (139), `Interaction/Concurrent/Independence.lean` (142),
`Interleaving.lean` (125), `Frontier.lean` (112), `docs/reference/parallel-composition.md` (136),
`PFunctor/Dynamical/DynComputation.lean` lines 1–520, `PFunctor/Parallel.lean` lines 1–120,
`Interaction/TwoParty/Lens/Strategy.lean` lines 1–60 and 360–470.

**Every declaration and docstring, proof bodies skipped by a filter [read]:**
`DynComputation.lean` 521–1035, `Handler/Free.lean` (150), `Free/Basic.lean` (329), `Free/Query.lean`
(63), `Free/Universal.lean` (456), `Free/Cursor/ReplayTree.lean` (87), `Handler/Hint.lean` (96),
`Free/HandlerMachine.lean` (246), `Dynamical/Behavior.lean` (67), `Concurrent/Spec.lean` (127),
`Concurrent/Refinement.lean` (249), `Concurrent/Trace.lean` (96),
`Dynamical/Responder/Parallel/Compatibility.lean` (125).

**Module docstring and selected declarations only [read]:** `Cofree.lean`, `Cofree/Universal.lean`,
`Dynamical/{Responder, Simulation, Run, CofreeMate, Trajectory}.lean`, `Lens/State.lean`,
`Comonoid.lean`, `Comonoid/Category.lean`, `Concurrent/{Control, Current, Equivalence, Execution,
Fairness, Liveness, Machine, MutualSafetyRefinement, Observation, Policy, Process, Profile}.lean`,
`TwoParty/Compose.lean` lines 40–70 and two theorem heads, `scripts/PolyFunAxiomSweep.lean` lines 1–80,
`docs/development/validation.md` (axiom parts).

**Not read:** `PFunctor/Basic.lean`, `Lens/Basic.lean` (1070), `ITree/*`, `IPFunctor/*`,
`Realizability/*`, `Free/{Path, Cursor, Replicate, WP, Cost, …}`, `Concurrent/{Run, Tree,
RoutedInterleave}` bodies, `Wiring*`. So "every module bearing on the topic, in full" is **not** met;
the list above is exact. I did not build the repo; nothing below was re-checked by Lean today.

### 1.1 Polynomials, lenses, Yoneda

`P.Obj X = Σ a, (P.B a → X)`. `Lens P Q` has `toFunA : P.A → Q.A` and
`toFunB : (a : P.A) → Q.B (toFunA a) → P.B a`. `y^S` has one position with directions `S`.

```lean
def fromPurePowerEquiv {S : Type uB} {Q : PFunctor.{uA₂, uB₂}} :
    Lens (y^S : PFunctor.{uA, uB}) Q ≃ Q.Obj S
-- toFun l := Obj.mk (l.toFunA PUnit.unit) (l.toFunB PUnit.unit); both round trips `rfl`

theorem fromPurePowerEquiv_comp (g : Lens Q R) (l : Lens (y^S) Q) :
    fromPurePowerEquiv (g ∘ₗ l) = g.mapObj (fromPurePowerEquiv l)          -- natural in Q, `rfl`
theorem fromPurePowerEquiv_comp_purePowerMap (l : Lens (y^R) Q) (f : R → S) :
    fromPurePowerEquiv (l ∘ₗ purePowerMap f) = Q.map f (fromPurePowerEquiv l)  -- natural in S, `rfl`

def equivPiObj : Lens P Q ≃ ((a : P.A) → Q.Obj (P.B a))                     -- both round trips `rfl`

def ofNatural (η : ∀ X : Type uB₁, P.Obj X → Q.Obj X) : Lens P Q
theorem mapObj_ofNatural (η) (hη : ∀ {X Y} (h : X → Y) (x : P.Obj X), η Y (P.map h x) = Q.map h (η X x))
    {X} (x : P.Obj X) : (ofNatural η).mapObj x = η X x
theorem existsUnique_mapObj (η) (hη : …same…) :
    ∃! l : Lens P Q, ∀ (X : Type uB₁) (x : P.Obj X), l.mapObj x = η X x
```

* Hypotheses: naturality `hη` is an explicit hypothesis. Components are taken only at the source's
  direction universe `uB₁` (the docstring says so: that is where the generic element `Obj.mk a id` lives).
* Axioms: the equivalences are `rfl`; `mapObj_ofNatural` uses naturality once. No classical step in
  the file **[read]**. I expect an empty axiom footprint for the `rfl` ones **[mine]**, not checked.
* The file cites Niu–Spivak by page (Lemma 1.10 p. 5, Prop 3.6 p. 42, Prop 3.44 p. 58, Cor 3.47 p. 59).
  Those page numbers are of the published edition; I did not check them.

### 1.2 Machines as lenses

```lean
abbrev DynSystem (S : Type u) (p : PFunctor.{uA, uB}) : Type _ := Lens (selfMonomial S) p
def expose (s : DynSystem S p) : S → p.A := s.toFunA
def update (s : DynSystem S p) : (st : S) → p.B (s.expose st) → S := s.toFunB
def out (s : DynSystem S p) (st : S) : p.Obj S := ⟨s.expose st, s.update st⟩
abbrev MooreMachine (S O I) := DynSystem S (O y^ I)
abbrev Closed (S) := DynSystem S y
```

* "A machine is a lens" is a **definition** here (`abbrev`), not a theorem. The coalgebra view `out`
  is a repackaging. There is no "Mealy machine" definition in `Dynamical/Basic.lean`.
* The Mealy form appears as the **responder** (`Dynamical/Responder.lean`): a system over the
  internal hom `q ⊸ y`, with
  ```lean
  def equivStateful : Responder S q ≃ Handler.Stateful Id S q     -- both round trips `rfl`
  -- Handler.Stateful m S q := Handler (StateT S m) q,  i.e.  (a : q.A) → S → m (q.B a × S)
  ```
  The docstring calls this the Kleisli–Mealy bridge and says the responder is "intrinsically
  deterministic"; effects belong to `Handler.Stateful m S q`.
* Behaviour (`Trajectory.lean`): `behavior s : S → M p := M.corec s.out`; `behavior_unique` (any map
  commuting with `out` equals it); `ObsEq` = equal behaviour trees.
* `Simulation.lean`:
  ```lean
  structure IsSimulation (D₁ : DynSystem S₁ p) (D₂ : DynSystem S₂ p) (R : S₁ → S₂ → Prop) : Prop where
    expose_eq : ∀ {s₁ s₂}, R s₁ s₂ → D₁.expose s₁ = D₂.expose s₂
    update_rel : ∀ {s₁ s₂} (h : R s₁ s₂) (d : p.B (D₁.expose s₁)),
        R (D₁.update s₁ d) (D₂.update s₂ (expose_eq h ▸ d))
  theorem behavior_eq_of_isSimulation (hsim : IsSimulation D₁ D₂ R) (h : R s₁ s₂) :
      D₁.behavior s₁ = D₂.behavior s₂
  ```
  The docstring notes it is step-synchronized; a stutter variant is "a later addition".
* Cofree side (`Cofree/Universal.lean`, `CofreeMate.lean`):
  ```lean
  def homEquiv (C : Comonoid) : Comonoid.Hom C (comonoid P) ≃ Lens C.carrier P
  def cofreeMate (system : DynSystem S P) : Comonoid.Hom (stateComonoid S) (CofreeP.comonoid P)
  theorem cofreeMate_toFunA : system.cofreeMate.toLens.toFunA = system.behavior
  theorem cofreeMate_unique …
  ```
  The docstring says the bundled adjunction is *not* installed, only the hom-set equivalence, and that
  the Ahman–Uustalu correspondence is given in the extraction direction only.

### 1.3 Free monad, handlers, universal property

`FreeM P α` is cslib's inductive free monad (`pure`, `liftBind a next`). `Handler m q := (a : q.A) → m (q.B a)`.

```lean
theorem liftMHom_unique (F : FreeM P →ᵐ m) (h : ∀ a, F (FreeM.lift a) = s a) : F = FreeM.liftMHom s
theorem liftM_natural (φ : m →ᵐ n) (x : FreeM P α) : φ (FreeM.liftM s x) = FreeM.liftM (fun a => φ (s a)) x
theorem liftM_mapLens (l : Lens P Q) (h : (a : Q.A) → m (Q.B a)) :
    ∀ x : FreeM P α, (x.mapLens l).liftM h = x.liftM (Handler.comapLens h l)
def equivWWithReturn : FreeM P α ≃ (P + C α).W                 -- plan = W-type of ask-or-return nodes
-- Handler/Free.lean
def comp (second : Handler m Q) (first : Handler (FreeM Q) P) : Handler m P   -- second.comp first a = (first a).liftM second
theorem liftM_comp : x.liftM (second.comp first) = (x.liftM first).liftM second
theorem comp_assoc : (third.comp second).comp first = third.comp (second.comp first)
-- Free/Universal.lean: the free ◃-monoid in Poly
def homEquiv : SubstMonoid.Hom (substMonoid P) M ≃ Lens P M.carrier
```

Hypotheses: `[Monad m] [LawfulMonad m]`. Proofs by induction on the program, with `funext`.

### 1.4 Machine implements program

```lean
structure DynComputation (p) (α) (β) extends Machine (p + C β) where
  init : α → State
def view (M) (state : M.State) : β ⊕ p.Obj M.State
def denote (M) (input : α) : Resumption p β := M.toDynSystem.behavior (M.init input)
def Implements (M : DynComputation p α β) (program : α → FreeM p β) : Prop :=
  ∀ input, M.denote input = FreeM.toResumption (program input)

abbrev ofStep {S} (stepFn : S → β ⊕ p.Obj S) (init : α → S) : DynComputation p α β
def ofFreeM (program : α → FreeM p β) : DynComputation p α β          -- State := FreeM p β
theorem implements_ofFreeM (program) : Implements (ofFreeM program) program
theorem implements_of_isSimulation (M) (program) (R : M.State → FreeM p β → Prop)
    (simulation : IsSimulation M.toDynSystem (ofFreeM program).toDynSystem R)
    (init_rel : ∀ input, R (M.init input) (program input)) : M.Implements program
theorem ObsEq.of_implements (hM : M.Implements program) (hN : N.Implements program) : ObsEq M N

def seqComp (M₁ : DynComputation p α β) (M₂ : DynComputation p β γ) : DynComputation p α γ
theorem seqComp_state : (M₁.seqComp M₂).State = (M₁.State ⊕ M₂.State)
theorem denote_seqComp : (M₁.seqComp M₂).denote input = Resumption.bind (M₁.denote input) M₂.denote
theorem Implements.seqComp (h₁ : M₁.Implements program₁) (h₂ : M₂.Implements program₂) :
    (M₁.seqComp M₂).Implements (fun input => FreeM.bind (program₁ input) program₂)
theorem seqComp_assoc_obsEq : ObsEq ((M₁.seqComp M₂).seqComp M₃) (M₁.seqComp (M₂.seqComp M₃))
theorem Implements.wrap (h : M.Implements program) (lens : Lens p q) :
    (M.wrap lens).Implements (fun input => (program input).mapLens lens)
```

* A returned state is a position of `C β` with no directions, so a finished machine has nothing left
  to ask. Return-to-ask handoff in `seqComp` takes no silent step.
* Associativity is stated up to `ObsEq` only; the docstring says structural equality is deliberately
  not claimed because the sum states nest differently.
* Equality is of coinductive `Resumption` values (M-type), proved by bisimulation (`Resumption.bisim`).
* No theorem in the file is about a state type being first-order or comparable. PolyFun has no notion
  of defunctionalization; `ofFreeM` keeps the term (with its functions) as the state.

### 1.5 Parallel sum and lockstep parallel composition

```lean
inductive ParallelChoice (A B) | left (value : A) | right (value : B) | both (left : A) (right : B)
def parallelSum (P Q) : PFunctor where
  A := ParallelChoice P.A Q.A
  B | .left a => P.B a | .right b => Q.B b | .both a b => P.B a × Q.B b

def parallel : FreeM P E → FreeM Q F → FreeM (P ∥ Q) (E × F)
  | .pure x, rightProgram => parallelAfterLeftReturn x rightProgram
  | .liftBind a next, .pure y => .liftBind (.left a) fun answer => parallel (next answer) (.pure y)
  | .liftBind a next, .liftBind b nextQ =>
      .liftBind (.both a b) fun answer => parallel (next answer.1) (nextQ answer.2)

theorem parallel_comm : FreeM.map (fun r => (r.2, r.1))
    ((FreeM.parallel l r).mapLens (Lens.parallelSumComm P Q)) = FreeM.parallel r l
theorem parallel_assoc, parallel_pureUnit_left, parallel_pureUnit_right   -- same shape

def Handler.parallel (leftHandler : Handler (FreeM R) P) (rightHandler : Handler (FreeM V) Q) :
    Handler (FreeM (R ∥ V)) (P ∥ Q)
  | .left a => FreeM.left (leftHandler a) | .right b => FreeM.right (rightHandler b)
  | .both a b => FreeM.parallel (leftHandler a) (rightHandler b)
theorem Handler.parallel_id : parallel (Handler.id P) (Handler.id Q) = Handler.id (P ∥ Q)
theorem left_liftM : (FreeM.left program).liftM (Handler.parallel lh rh) = FreeM.left (program.liftM lh)

def Handler.parallelSeq [Monad m] (left : Handler m P) (right : Handler m Q) : Handler m (P ∥ Q)
  | .both first second => do let a ← left first; let b ← right second; pure (a, b)   -- plus the one-sided cases
```

Lens level, all proved: `parallelSumMap_id`, `parallelSumMap_comp_parallelSumMap`,
`parallelSumComm_comp_parallelSumComm`, `parallelSumComm_natural`, `parallelSumAssoc_natural`,
`parallelSumAssoc_pentagon`, `parallelSumComm_hexagon_forward`, `parallelSum_triangle`, unitor
naturality. The two interfaces must share a direction universe.

The counterexample (test file, lines 255–283):

```lean
abbrev Step : PFunctor.{0, 0} := ⟨Bool, fun _ => PUnit⟩
def firstLeft   : Handler (FreeM Step) Step := fun _ => FreeM.liftBind false fun _ => FreeM.liftBind true FreeM.pure
def firstRight  : Handler (FreeM Step) Step := fun _ => FreeM.lift false
def secondLeft  : Handler (FreeM Step) Step | false => FreeM.pure PUnit.unit | true => FreeM.lift true
def secondRight : Handler (FreeM Step) Step := fun _ => FreeM.lift false
-- root of ((parallel secondLeft secondRight).comp (parallel firstLeft firstRight)) (.both false false) = some (.right false)
-- root of (parallel (secondLeft.comp firstLeft) (secondRight.comp firstRight)) (.both false false)   = some (.both true false)
theorem handler_parallel_comp_fails :
    (Handler.parallel secondLeft secondRight).comp (Handler.parallel firstLeft firstRight) ≠
      Handler.parallel (secondLeft.comp firstLeft) (secondRight.comp firstRight)
```

What the repo says about a remedy, in the module docstring: an interchange law "needs an additional
scheduling or commutativity discipline". No such law is stated in `Free/Parallel.lean`. The reference
doc adds that recursive `Wiring` is not claimed race-free and would need an ownership discipline.

The positive results that exist (`Responder/Parallel/Compatibility.lean`):

```lean
theorem runFree_parallel (left : Responder State₁ P) (right : Responder State₂ Q)
    (leftProgram : FreeM P E) (rightProgram : FreeM Q F) (leftState) (rightState) :
    (parallel left right).runFree (FreeM.parallel leftProgram rightProgram) (leftState, rightState) =
      let leftResult := left.runFree leftProgram leftState
      let rightResult := right.runFree rightProgram rightState
      ((leftResult.1, rightResult.1), (leftResult.2, rightResult.2))
theorem reindex_parallel (leftHandler : Handler (FreeM P) R) (rightHandler : Handler (FreeM Q) V) (left) (right) :
    reindex (Handler.parallel leftHandler rightHandler) (parallel left right) =
      parallel (reindex leftHandler left) (reindex rightHandler right)
theorem sum_eq_reindex_parallel : sum left right = reindex (Handler.ofLens (Lens.sumToParallel P Q)) (parallel left right)
```

Hypothesis that makes these true: the two responders have **product state**; a left request cannot
touch the right state. This is separation, a stronger condition than commutation.

### 1.6 Concurrency layer

```lean
inductive Spec | done | node (Moves : Type u) (rest : Moves → Spec) | par (left right : Spec)
inductive Front : Spec → Type (u + 1) | move (x : Moves) | left (event : Front left) | right (event : Front right)
def residual : {S : Spec} → Front S → Spec
inductive Independent : {S : Spec} → Front S → Front S → Type (u + 1)   -- left_right, right_left, left, right
theorem Independent.diamond : (h : Independent event₁ event₂) → residual (afterLeft h) = residual (afterRight h)
inductive Trace.Equiv : Trace S → Trace S → Prop     -- refl, step, swap (uses diamond), symm, trans
theorem Trace.Equiv.length_eq : Equiv trace₁ trace₂ → trace₁.length = trace₂.length
```

* `Spec` has moves and continuations only: no responses, no world. `Independent` holds exactly for
  events in different `par` branches. There is deliberately no constructor for two moves of one node.
* `diamond` is equality of residual *syntax*. It is proved by structural recursion with `rfl` and
  `congrArg`.
* The `Interleaving` docstring says it supplies the relation and "does not package a quotient carrier
  or a normal-form algorithm".
* I found **no** theorem saying equivalent traces produce the same result under some semantics.
* `Refinement.lean`: `SafetyRefinement impl spec matchStep` is forward simulation with a step-matching
  relation; `safe_of_satisfies` transfers safety given that fairness transfers; `*_mapRun` lemmas
  preserve events, tickets, controllers, observations on run prefixes. `matchPath` is
  `noncomputable`; the generic `matchDir` uses `Classical.choose`.
* `Process.lean` (docstring): a process is a residual state exposing one finite sequential episode;
  schedulers, fairness (`Fairness.lean`, via tickets and `Filter.atTop`), policies are separate layers.

### 1.7 The commutativity discipline the survey missed

`Interaction/TwoParty/Lens/Strategy.lean` (two-party protocols with a focal party and a counterpart):

```lean
def ActionsCommute {m} [Monad m] {A B : Type u} (p : m A) (c : m B) : Prop :=
  ∀ (R : Type u) (k : A → B → m R),
    (p >>= fun a => c >>= fun b => k a b) = (c >>= fun b => p >>= fun a => k a b)
theorem ActionsCommute.pure_right (p : m A) (b : B) : ActionsCommute p (pure b)
theorem ActionsCommute.pure_left  (a : A) (c : m B) : ActionsCommute (pure a) c
def SlotsCommute [Monad m] : (s : FreeM P PUnit) → Focal l m s OutP → Counterpart l m s OutC → Prop
  -- recursively: each node's two slots factor into commuting actions; at a leaf the terminal actions commute
theorem runWith_focalFirst_eq_counterpartFirst [Monad m] [LawfulMonad m] (s) (p) (c)
    (h : SlotsCommute s p c) : runWith .focalFirst s p c = runWith .counterpartFirst s p c
theorem PureObservers.slotsCommute (h : PureObservers s p c) : SlotsCommute s p c
```

and `TwoParty/Compose.lean`:

```lean
class LawfulCommMonad (m : Type u → Type u) [Monad m] extends LawfulMonad m where
  bind_comm : (ma : m α) → (mb : m β) → (k : α → β → m γ) →
    (do let a ← ma; let b ← mb; k a b) = (do let b ← mb; let a ← ma; k a b)
theorem run_compFlat_appendFlat [LawfulCommMonad m] …    -- sequential composition of strategies factors
```

* `ActionsCommute` quantifies over *every continuation that sees both results*. So it covers the
  state and the answers together. That is exactly what `Plans.Mislabelled` found is needed ("the
  world's state commutes there; its answers do not").
* The theorem is about two schedules (focal first, counterpart first) of one protocol tree, not about
  n requests in flight under an arbitrary completion order.

### 1.8 Replay trees and hints

`ReplayTree program` is a finite family of executions of one program that share typed prefixes
(`leaf path`, or `branch occurrence arity answers children` where each child continues
`occurrence.resume (answers i)`). `Leaf.output_path`, `Leaf.trace_path_branch`. It is built for
rewinding (several answers tried at one occurrence), not for record-and-replay of one run.
`Handler/Hint.lean`: `exists_preservesSettled_iff` (a decoder from a public hint exists exactly when
states with equal hints never answer a request differently). Neither matches the design's replay.

The nearer object for a log is `FreeM.Path program` with `Path.ofHandler` (the path an oracle
selects; used in `Free/Query.lean`). I did not read `Free/Path.lean`.

### 1.9 Grep of the whole repo

Command: `grep -rIEi --include='*.lean' --include='*.md' -- PATTERN .` at the repo root.

| pattern | files / lines | what the hits are |
|---|---|---|
| `sequence number\|seqnum\|seq_num\|SeqNum` | 0 / 0 | nothing |
| `barrier` | 0 / 0 | nothing |
| `confluen` | 0 / 0 | nothing |
| `Query/Command\|query/command\|CQS` | 0 / 0 | nothing |
| `reorder` | 30 / 124 | all are the substring in "p**reorder**" (ordered monads). No reorder buffer. |
| `idempot` | 2 / 2 | universe lifting; one example lemma `Poll.record_idempotent` |
| `in-order\|inOrder\|in order of` | 1 hit | a comment about universe parameters |
| `cancel` | 46 / 109 | arithmetic cancellation and cancellable lenses. No cancelling of requests. |
| `\brac(e\|es\|ing\|e-free)\b` | 6 lines | two in `parallel-composition.md` (race freedom is *not* claimed); the rest unrelated |
| `\bquery\b` | 203 / 2077 | "query" is PolyFun's word for any operation of an interface. No query-versus-command distinction. |
| `\bcommand\b` | 65 / 374 | Lean elaborator commands and CLI commands |
| `commutativ` | 33 / 75 | commutative comonoids, monoidal symmetry, cost monoids |
| `(handler\|effect\|monad…).{0,60}commut` and reverse | about 30 lines | monad morphisms commuting with folds; **`ActionsCommute`, `SlotsCommute`, `LawfulCommMonad`** (1.7); the two disclaimers in `Free/Parallel.lean` |
| `determinis` | 108 / 315 | deterministic automata, deterministic strategies and schedulers in examples. No determinism-under-all-schedules theorem found among the hits I opened (`Interaction/`, `Parallel`). |
| `schedul` | 95 / 1617 | the `Concurrent` and `Open` layers: schedulers, fairness, policies |

### 1.10 Constructive status

* Policy: `scripts/PolyFunAxiomSweep.lean` walks the compiled environment and fails on `sorryAx` or
  any axiom other than `propext`, `Classical.choice`, `Quot.sound`. `scripts/axiom_baseline.json` is
  `{"sorry": [], "nonstandard": []}`. No per-declaration report is committed **[read]**.
* So the repo is classical-by-permission. Which theorem uses which standard axiom cannot be read from
  the repo without building; I did not build.
* By inspection **[mine]**: the Yoneda equivalences and `diamond` are `rfl`-level; the `FreeM`
  parallel laws and handler laws use `funext` (in Lean, `Quot.sound`); everything about `behavior`,
  `Resumption`, `Implements` rests on Mathlib's M-type; `Dynamical/Refinement.lean` uses
  `Classical.choose`.
* For Agda `--safe --without-K`: the inductive statements port with pointwise equality in place of
  `funext`. The `Implements` statement is an equality of coinductive values and will need a
  bisimulation relation instead, or fuel as `Poly.Run.Machine.machine-runs-plan` already does.

### 1.11 Correspondence table

| design piece | PolyFun object | relation | exact statement |
|---|---|---|---|
| protocol (requests, answer type per request) | `PFunctor` (`A`, `B : A → Type`) | same | `Req = P.A`, `Ans r = P.B r` |
| `query` / `command` tag | none on `PFunctor`; `ActionsCommute p c` on monadic actions | nearest, no tag | a request is a query if its handler action commutes, in `ActionsCommute`'s sense, with every query's action **[mine]** |
| world, with state | `Handler (StateT σ m) P`; deterministic: `Responder S P` | same | `Responder S P ≃ ((a : P.A) → S → P.B a × S)` (`equivStateful`, `rfl`) |
| mock world | another `Handler` | same | freeness: `liftMHom_unique` |
| plan, sequential reading | `FreeM P α` | same | `FreeM P α ≃ (P + C α).W` |
| `call!(sub-plan)` | `FreeM.bind`; on machines `seqComp` | same | `denote_seqComp` |
| plan compiled to a machine | `DynComputation P α β` with `Implements` | same shape of statement | `M.denote i = toResumption (program i)`; proof method `implements_of_isSimulation` |
| "the state is data" | nothing | absent | `ofFreeM` has `State := FreeM p β` |
| logic machine `step : S → T → S × List R` | `Responder S (T y^(List R))`, equally `Handler.Stateful Id S` of it | same **[mine]** | by `equivStateful`: `(t : T) → S → List R × S`. It is a *world* for the dual interface. It is not a `DynSystem S P`. |
| independent asks as a product | `FreeM.parallel` over `P ∥ Q`, node `.both a b` | special case, with a mismatch | same result (`runFree_parallel`, separate state). Mismatch: lockstep delivers both answers at once; the design lets answers arrive in any order and hides the order. |
| `each!` | not found in what I read (`Free/Replicate.lean` not read) | unknown | — |
| `first!` | nothing in the free layer; `Spec.par` with a scheduler picking a `Front` | analogy | a race is a scheduler choice; no combinator returning which side won |
| command as barrier | `Handler.parallelSeq` | analogy | fixes left-then-right inside one joint request; no theorem |
| in-order adapter | nothing | absent | grep, 1.9 |
| four-clause contract, `Satisfies` | nothing | absent | — |
| replay from a log | `FreeM.Path`, `Path.ofHandler`; `ReplayTree` is for rewinding | analogy | — |
| cancellation | nothing | absent | grep, 1.9 |
| wiring of several machines | `Wiring`, `Handler.sigma`, `Lens` composition | not examined | — |

---

## 2. Aberlé, "Compositional Program Verification with Polynomial Functors in Dependent Type Theory"

arXiv:2604.01303v1, 2026-04-01, one version, submitted to ACT 2026. **[read]**: PDF downloaded and
converted with `pdftotext` (28 pages, 1324 lines), read whole, apart from the dependent half of
Appendix D, where I read the definitions used here and the comment headings of the rest. TeX source
tarball checked for other files. Section list: 1 Introduction; 2 Polynomial functors and
interfaces; 3 Modules and composition; 4 Coalgebraic operational semantics; 5 Dependent polynomials;
6 Verified operational semantics; 7 Categorical perspective; 8 Related work; 9 Conclusion; A
Concurrency and relational verification; B Connection to "Pattern Runs on Matter"; C Extended
examples; D Full Agda code. Pages: body 1–12, references 13, A 13–17, B 17, C 18–20, D 20–28.

### 2.1 Definitions

```agda
{-# OPTIONS --without-K --guardedness #-}
module cpv where            -- imports only Agda.Builtin.Unit, Sigma (and Nat in one example)

Poly : Set₁
Poly = Σ Set (λ A → A → Set)
_⇒_ : Poly → (Set → Set) → Set
(A , B) ⇒ F = (x : A) → F (B x)

data Free (p : Poly) (C : Set) : Set where
  return : C → Free p C
  bind   : (x : p .fst) → (p .snd x → Free p C) → Free p C

-- Definition 2.1: an implementation of p depending on q is a morphism  p ⇒ Free q
_∘_  : (p ⇒ Free q) → (q ⇒ Free r) → (p ⇒ Free r)           -- f ∘ g = λ a → Free⇒ (f a) g
comp : (U : Set) → (p ⇒ Free (sum U q)) → ((u : U) → q u ⇒ Free r) → p ⇒ Free r

record Mealy (p : Poly) : Set where     -- Definition 4.1
  coinductive
  field app : (x : p .fst) → p .snd x × Mealy p

run-mealy  : Free p C → Mealy p → C × Mealy p
prog→mealy : (f : p ⇒ Free q) → Mealy q → Mealy p
state-mealy : {S : Set} → S → Mealy (State S)

DepPoly (A , B) = Σ (A → Set) (λ C → (x : A) → C x → B x → Set)     -- Definition 5.1: pre and post conditions
record DepMealy (p : Poly) (r : DepPoly p) (m : Mealy p) : Set where   -- Definition 6.1
  coinductive
  field appD : (x : p .fst) (y : r .fst x) → r .snd x y (m .app x .fst) × DepMealy p r (m .app x .snd)
prog→mealyD : (⇒Dep p r (FreeDep q s) f) → DepMealy q s m → DepMealy p r (prog→mealy f m)
```

Appendix A (concurrency):

```agda
data _∨_ (A B : Set) : Set where  left : A → A ∨ B ;  right : B → A ∨ B ;  both : A → B → A ∨ B
_||_ : Poly → Poly → Poly
_||_ (A , B) (C , D) .fst = A ∨ C
_||_ (A , B) (C , D) .snd (left a) = B a
_||_ (A , B) (C , D) .snd (right c) = D c
_||_ (A , B) (C , D) .snd (both a c) = B a × D c
_||Dep_ : {p q : Poly} → DepPoly p → DepPoly q → DepPoly (p || q)   -- defined; joint case is the product of evidence
bothProg (return e) (return f) = return (e , f)
bothProg (bind a k) (return f) = bind (left a)  (λ b → bothProg (k b) (return f))
bothProg (return e) (bind c h) = bind (right c) (λ d → bothProg (return e) (h d))
bothProg (bind a k) (bind c h) = bind (both a c) (λ (b , d) → bothProg (k b) (h d))
_||Prog_ f g (left a) = leftProg (f a) ; … (right c) = rightProg (g c) ; … (both a c) = bothProg (f a) (g c)
-- _mealy||_ : left advances m₁ only; right advances m₂ only; both advances both and returns the pair
```

### 2.2 What is proved, sketched, asserted

| item | statement | status in the paper |
|---|---|---|
| Theorem 3.1 | a wiring diagram with an implementation for each box induces an implementation of its output over its inputs | proved: the two-clause Agda term `compose`, by induction on the diagram |
| Theorem 5.3 | verifications compose along wiring diagrams as implementations do | one sentence of proof; Agda has the n-ary step `compDep` only. There is no dependent counterpart of `compose` in the listing (0 hits for one). |
| Proposition 6.2 | a verified implementation carries a dependent Mealy machine on `q` to one on `p` | proved by the Agda term `prog→mealyD` (with `run-mealyD`) |
| Proposition 6.3 | dependent Mealy machines are closed under binary sums | proved by the Agda term `_depMealy⊕_` |
| Definition 7.1 and the claims after it | `Int` = Kleisli category of `Free`; `Mealy : Int^op → Set` lax monoidal; `π : Spec → Int` strict monoidal; `DepMealy ⇒ Mealy ∘ π` monoidal natural | **all asserted**. No category, functor law, coherence or naturality is in the Agda. |
| `prog→mealy` is functorial | — | asserted |
| `∥` is symmetric monoidal with unit `zeroPoly` | — | asserted. The text says it will "exhibit this" by the operations that follow, which are `leftProg`, `rightProg`, `bothProg`, `||Prog`: no unitor, associator, symmetry or law. |
| `p ∥ q ≅ p ⊕ q ⊕ (p ⊗ q)` | — | asserted |
| `∥` is affine (weakening, no contraction) while `⊕` has a codiagonal; hence no races on interface effects | — | asserted in prose; one quoted phrase: "a wire cannot be used in two places simultaneously" |
| interchange or functoriality of `||Prog` | — | **not stated at all** |
| Appendix B | `Mealy q` is the cofree comonad on `[q, y]`; `prog→mealy f` is the forward part of a map built from Libkind–Spivak's module map | derivation sketch, no Agda |

Gaps seen **[read]**:

* Appendix A's code is absent from the Appendix D listing (which the paper calls the full code). The
  paper says the whole development is formalized; the listing does not show it for the concurrency part.
* No law is stated for `prog→mealy` (functoriality), for `_mealy⊕_` (coherence), or for `||Prog`.
* The definition of `Mealy` cites Niu–Spivak Ch. 4 and Myers for Mealy machines, and states without
  proof that `Mealy p` is the final coalgebra of `X ↦ Π_{a:A} B(a) × X`.

(The first version of this file listed two "defects" here, a `∨` in the joint case and a missing
argument of `_mealy⊕_`. Both were errors of the fetch tool; see 0.4.)

Flags: `--without-K --guardedness`. No `--safe`, no postulates, no holes, no `TERMINATING`, no
standard library.

Source of the Agda: none found. The arXiv source tarball (`https://arxiv.org/e-print/2604.01303`)
contains `paper-eptcs.tex`, `eptcs.cls` and a build manifest, nothing else **[read]**. The TeX has no
URL other than DOIs and arXiv links. The abstract page lists no ancillary files. A web search for the
title with "cpv.agda" and "github" found nothing. The only public mechanized rendering I know is
PolyFun's Lean port (`Parallel.lean`, `Free/Parallel.lean`, `Display/*`, `Responder/Parallel/*`).

Not cited: interaction trees, Hancock–Setzer, Yoneda, Moore machines (none is mentioned; checked
against the reference list, which has ten entries). Cited:
Niu–Spivak, Libkind–Spivak, Ahman–Bauer (runners), Abbott–Altenkirch–Ghani, Gambino–Hyland, Myers,
Spivak 2013 and 2022, Spivak–Tan.

### 2.3 Correspondence table

| design piece | Aberlé's object | relation | exact statement |
|---|---|---|---|
| protocol | `Poly` | same | — |
| plan | `Free p C`; a plan with parameters is `p ⇒ Free q` | same | — |
| world | `Mealy p` (coinductive answerer); `state-mealy` | same, deterministic | `app : (x : Req) → Ans x × Mealy p` |
| the crate's "Mealy-style machine" for logic | not this `Mealy` | **mismatch of names** | Aberlé's Mealy machine answers requests. The crate's logic machine asks them. |
| plan compiled to a state machine | nothing | absent | `prog→mealy` turns a *world for q* into a *world for p*; it does not compile a plan |
| tuners at the bin (`Cached`, `Capped`) | `prog→mealy f` | analogy | a world for the same interface built from a world below it |
| independent asks | `bothProg`, `_||_` | same idea, unverified | definition only; no law |
| "queries commute" | affineness of `∥` | different mechanism | Aberlé avoids interference by forbidding two uses of one interface. The design allows two queries to the same service and assumes they commute. |
| contracts on machines | `DepPoly` (pre and post conditions per call), `DepMealy` | different axis | Hoare-style specifications of each call, not clauses about streams of arrivals |
| `Wiring` (router) | wiring diagrams, `compose` | analogy | boxes are implementations; wires are interfaces |
| order, race, replay, cancellation | nothing | absent | — |

---

## 3. Niu and Spivak, "Polynomial Functors: A Mathematical Theory of Interaction"

Source: https://github.com/ToposInstitute/poly, commit `f9d60e9ec02ee186b43fc5344fdb8c1c2acbec18`
(2024-07-17). `P1-Polynomials.tex` 9121 lines, `P2-Comonoids.tex` 10766 lines.

**Read [read]**, with pictures and solutions stripped: P1 lines 26–296 (§1.1), 1913–2110 (§3.1 and the
start of §3.2), 3146–3330 (§3.7), 4522–4640 (§4.1), 5028–5080 (§4.2 definition and remark), 7235–7585
(§4.5, closure of ⊗); P2 lines 3332–3420 (left coclosure), 7689–7740 and 9121–9300 (cofree comonoid).
For the rest I listed the named definitions and theorems by grep. Numbers below are from PolyFun's
citations of the published edition where I give them; labels are from the source.

**Greps on the three part files:** `-i mealy`: **0 hits**. `-i 'free monad'`: **0 hits**. So this
edition does not name Mealy machines and has no free monad. The free monad on a polynomial is in
Libkind–Spivak (section 4.3).

**Checked afterwards against the arXiv edition** (arXiv:2312.00990v2, 16 Aug 2024, 372 pages,
downloaded and converted) **[read]**, by grep and by reading the cited statements: the same two
greps give 0 and 0; the numbering PolyFun uses is this edition's (Lemma 1.10, Exercise 3.2,
Prop. 3.6, Prop. 3.44, Cor. 3.47, Def. 4.1, Def. 4.18, eq. (4.82), Prop. 4.85, Example 4.92,
Def. 3.65 for `⊗`, Prop. 6.57 for the left coclosure, Def. 7.14, Thm. 7.28, Thm. 8.45 for the cofree
comonoid). The `**` placeholder in the uniqueness half of Thm. 8.45's proof is in this edition too.
The printed Cambridge edition (2025) remains unseen.

### 3.1 Yoneda

* `lemma.yoneda` (Lemma 1.10): for a functor `F : Set → Set` and a set `S`,
  `F(S) ≅ Set^Set(y^S, F)`, natural in `S` and `F`. This is the ordinary Yoneda lemma. The proof gives
  the two maps (`m ↦ m_S(id_S)` and `a ↦ (g ↦ F(g)(a))`) and leaves the checks as an exercise.
* `exc.poly_morph_yoneda`: `Poly(y^S, q) ≅ q(S)`, natural in both. An exercise, with the hint "use
  the Yoneda lemma". This is what PolyFun calls Yoneda for polynomials.
* `prop.lens-prod-sum` (Prop. 3.6):
  `Poly(p, q) ≅ Π_{i ∈ p(1)} Σ_{j ∈ q(1)} p[i]^{q[j]}`.
  Proof: `p ≅ Σ_i y^{p[i]}` is a coproduct *in Poly*; the universal property of the coproduct gives
  `Π_i Poly(y^{p[i]}, q)`; Yoneda gives `Π_i q(p[i])`.
* `prop.morph_arena_to_func`, `cor.morph_func_to_arena`: the translation both ways. A lens
  `(f₁, f♯)` acts by `(i, g) ↦ (f₁ i, f♯_i ; g)`; a natural transformation `f` gives the lens
  `(f₁ i, f♯_i) = f_{p[i]}(i, id_{p[i]})`. The book calls the proof of the Yoneda lemma its
  "Rosetta Stone" for this translation.
* A lens is *defined* as a natural transformation (`def.poly_cat`); Poly is a full subcategory of
  `Set^Set`. The positions-and-directions form is the derived one.

### 3.2 Machines

* `def.moore_machine`: sets `S`, `I`, `A`; `return : S → I`; `update : S × A → S`.
* `def.moore_machine2`: an `(A, I)`-Moore machine with states `S` is a lens `S·y^S → I·y^A`.
* `def.gen_moore`: a dependent dynamical system is a lens `φ : S·y^S → p`; `φ₁ : S → p(1)` is the
  return function, `φ♯_s : p[φ₁ s] → S` the update. A remark explains why the available directions
  may depend on the *position* and not on the hidden state.
* **Mealy machines: not encoded by name.** The book's own tool for them is the closure of `⊗`
  (§4.5): `[q, r] := Π_{j ∈ q(1)} r ∘ (q[j]·y)`, with `Poly(p ⊗ q, r) ≅ Poly(p, [q, r])`
  (`prop.parallel_closure`; proof by coproducts and two uses of Yoneda). In particular
  `[q, y] ≅ Π_{j} q[j]·y`, whose positions pick a direction at every position of `q`, and
  `[A·y, y] ≅ y^A`, `[y^A, y] ≅ A·y`.
  **[mine]** from that formula: `[A·y, B·y] ≅ B^A · y^A`, so a lens `S·y^S → [A·y, B·y]` is
  `S → B^A` with `S × A → S`, which is a Mealy machine `S × A → S × B`. And a lens `S·y^S → [q, y]`
  is a stateful answerer for `q` (PolyFun's `Responder`, which cites (4.82) and Ex 4.92 of the
  published edition; Aberlé's `Mealy q`).
* Parallel product (`def.parallel`): `p ⊗ q := Σ_i Σ_j y^{p[i] × q[j]}`. Two systems juxtapose as
  `S·y^S ⊗ T·y^T ≅ (S×T)·y^{S×T} → p ⊗ q`. An interaction pattern (wiring diagram) is a lens
  `p₁ ⊗ … ⊗ p_n → q`. This `⊗` is synchronous: one step of the whole is one step of each part.

### 3.3 Composition product, comonoids, cofree

* `def.comp`: `p ◁ q` is composition of functors. A lens `p → q ◁ r` is a two-stage interaction.
* `prop.comp_left_coclosed` (attributed to Meyers): `Poly(p, r ◁ q) ≅ Poly([q/p], r)` with
  `[q/p] := Σ_{i ∈ p(1)} y^{q(p[i])}`. The text notes (crediting Trimble) that this is the left Kan
  extension of `p` along `q`.
* `def.comonoid`, `thm.ahman_uustalu`: comonoids in `(Poly, ◁, y)` are exactly small categories;
  morphisms are retrofunctors (`def.retrofunctor`). The state system `S·y^S` is the comonoid whose
  category has one arrow between any two states.
* `prop.n_duplication`: `δ⁽ⁿ⁾ : c → c^{◁n}`; `Run_n(φ) = δ⁽ⁿ⁾ ; φ^{◁n} : S·y^S → p^{◁n}` is n steps.
* `def.poly_tree`: a `p`-tree is a rooted tree whose every vertex carries a `p`-position and a
  bijection from its children to the directions there. These are possibly infinite: behaviour trees.
* `thm.cofree`: the forgetful `U : Cat♯ → Poly` has a right adjoint; the carrier of the cofree
  comonoid on `p` is the limit of a diagram of the `p^{◁n}`;
  `Poly(c, p) ≅ Cat♯(C, cofree(p))`.
  Existence is proved in the source. The uniqueness paragraph ends with a `**` marker in this commit,
  so the proof is incomplete *in this copy* **[read]**; the published book presumably completes it
  **[recall]**.
* What the cofree comonoid classifies: a dynamical system `φ : S·y^S → p` has a mate
  `S·y^S ⇸ cofree(p)`, sending each state to its `p`-behaviour tree and each vertex of that tree back
  to the state reached there. An example reads the tree as the decision tree of all input sequences.
* Also stated: `Cat♯ → Poly` is comonadic (attributed to Porst).

### 3.4 Correspondence table

| design piece | book object | relation | exact statement |
|---|---|---|---|
| protocol | polynomial `p` | same | requests `p(1)`, answers `p[i]` |
| plan-as-machine with state `S` | lens `S·y^S → p + A` | same | Prop. 3.6 with domain `S·y^S` |
| world, deterministic with state `S` | lens `S·y^S → [p, y]` | same **[mine]** from §4.5 | positions of `[p, y]` are choices of an answer for every request |
| logic machine `S × T → S × List R` | lens `S·y^S → [T·y, (List R)·y]` | same **[mine]** | from the closure formula |
| plan (finite) | not in this edition | absent | free monad: Libkind–Spivak |
| all runs of a machine | mate into `cofree(p)` | same | `thm.cofree` |
| independent asks together | `⊗` | analogy | `⊗` is one joint request with a pair of answers; no "either may answer first" |
| `Wiring`, router | lens `p₁ ⊗ … ⊗ p_n → q` | analogy | the router's `match` is the on-directions map **[mine]** |
| order, contracts, race, cancellation | nothing | absent | — |

---

## 4. Spivak's papers; Hancock, Setzer, Hyvernat

Marks are per subsection. PDFs were converted with `pdftotext`; for each paper I checked every
numbered statement I cite against the text and read the passages around them. None was read cover to
cover except where said.

### 4.1 Spivak, "Poly: an abundant categorical setting for mode-dependent dynamics" (arXiv:2005.01894)

**[read]** 14 pages; §3.1 read in full, the rest by statement and grep (`mealy`: 0 hits).

* Proposition 3.1: for sets `S, A, B` the following are the same: Moore machines with inputs `A` and
  outputs `B`; coalgebras for `B·y^A`; lenses `S·y^S → B·y^A`.
* Definition 3.2: a mode-dependent dynamical system is a comonoid `C` in `(Poly, ∘)` with a map `C → p`.
* Internal hom `[p, q] ≅ Π_{i ∈ p(1)} q ∘ (p_i·y)` (eq. 11). Wiring diagrams as lenses out of a `⊗`.
* Theorem 2.6 (Ahman–Uustalu) is cited. A footnote describes the cofree comonoid; its positions are
  the terminal `p`-coalgebra.
* **Mealy machines are not treated.** Yoneda is used for `y^A → y^B` and in deriving the closures.

### 4.2 Spivak, "Learners' Languages" (arXiv:2103.01189v3)

**[read]** 15 pages; §2.2 read in full, the rest by statement (`mealy`: 0 hits).

* Def. 2.10, Prop. 2.11: a `p`-coalgebra `S → p ◁ S` is a lens `S·y^S → p`. The proof is one line:
  an isomorphism `Poly(S, p ◁ S) ≅ Poly(S·y^S, p)` "by direct calculation". Yoneda is not invoked.
  Warning 2.12 adds that coalgebra *morphisms* are not triangles of lenses over `p`.
* Prop. 2.13: `p ↦ p-Coalg` is a lax monoidal functor `Poly → Cat`.
* Prop. 2.18: `Learn(A, B) ≅ [A·y^A, B·y^B]-Coalg`. Def. 2.19: `Org(p₁,…,p_k; p′) := [p₁ ⊗ … ⊗ p_k, p′]-Coalg`.
* Theorem 3.3: `p-Coalg ≅ Tree_p-Set`, copresheaves on the free category on the graph of `p`-trees;
  hence `p-Coalg` is a topos.
* Mealy machines are not treated; the paper speaks of "generalized Moore machines" whose interface
  is an internal hom. Yoneda is used once, to split a lens into its two parts.

### 4.3 Libkind and Spivak, "Pattern Runs on Matter" (arXiv:2404.16321)

**[read]** TeX source: introduction, §2 (free monad), §3 (cofree, module) and the first two
applications of §4 read in full; the appendices (proofs) by statement only. Numbers from the PDF.

* Def. 2.3: for `κ`-small `p`, `m_p := p₍κ₎`, where `p₍₀₎ = y`, `p₍α+1₎ = y + p ◁ p₍α₎`, colimits at
  limit ordinals. After Cor. 2.12: `m_p ≅ y + p ◁ m_p`. Positions of `m_p` are decision trees;
  directions are their dangling leaves (the paths). Example 2.5: `m_y ≅ ℕ·y`.
* Prop. 2.9: `m_p` is a `◁`-monoid. Thm. 2.11: `m_- : Poly → Mod(Poly)` is left adjoint to the
  forgetful functor (free `◁`-monoid). Proofs of 2.8, 2.10, 2.11 are in the appendix.
* Prop. 3.1, Thm. 3.2: cofree comonad `c_q` as a limit; positions are behaviour trees; cofree adjunction.
* Eq. (1): `Ξ_{p,q} : m_p ⊗ c_q → m_{p⊗q}`, built from `p ⊗ c_q → p ⊗ q → m_{p⊗q}` by currying and the
  free-monad adjunction; the paper identifies it with the monad–comonad interaction law of Katsumata
  et al. Prop. 3.3: natural. Thm. 3.4: `m_-` with `Ξ` is a left module over the lax monoidal functor
  `c_-` (Prop. C.1 gives `c_p ⊗ c_q → c_{p⊗q}` and `y → c_y`).
* §4.1: `[p, y] = (Π_P p[P])·y^{p(1)}` is the "universal answerer" for `p`. An answerer is a map
  `y → c_{[p,y]}`, and it always factors as `y → S·y^S → c_{[p,y]}`: a dynamical system that outputs
  answers and inputs questions, with an initial state. That is the design's world, stated as such.
* §4.2: a program is a map `r → m_p`; an operating system is `y → c_{[p,y]}`; the run is
  `r ≅ r ⊗ y → m_p ⊗ c_{[p,y]} → m_{p⊗[p,y]} → m_y ≅ ℕ·y`. This is the categorical form of "a plan
  runs against a world", and the source of Aberlé's Appendix B.
* Paper proofs, deferred to appendices that I did not read; nothing mechanized. PolyFun ports it
  (`PatternRunsOnMatter/*`, not read). Mealy machines and Yoneda are not named.

### 4.4 Spivak, "Interactions that reshape the interfaces of the interacting parties" (arXiv:2602.17917v1, 2026-02-20)

**[read]** 20 pages; Def. 3.1, Example 3.2, Prop. 3.9 and the statement list read; the rest not.

* Def. 3.1: a polynomial tree is an element of the terminal coalgebra `c_{u◁u}(1)`, a coinductive
  tree whose nodes carry polynomials; each round of interaction selects the next node.
* Def. 3.5, Prop. 3.8: morphisms `PolyTr(p, q)` as a limit of finite approximations.
  Prop. 3.9: `PolyTr(p̄, q̄) ≅ c_{[p,q]}(1)` for constant trees. Thm. 3.16: `PolyTr` is monoidal closed.
* Example 3.2: a server whose available requests change after login.
* Relevance: this is the state-dependent protocol (open item 1 of the design: an ordered port may
  receive only answers to its own requests). Hancock, Setzer and "interaction structure" are **not
  cited** (grep of the text: 0 hits; session types are cited instead); the state-dependent
  interfaces of 4.5 are the same idea, older and already in Agda.

### 4.5 Hancock and Setzer; Michelbrink and Setzer; Hancock and Hyvernat

* **Setzer, Hancock, "Interactive Programs and Weakly Final Coalgebras in Dependent Type Theory
  (Extended Version)"** (Dagstuhl Seminar Proceedings 04381, 2005; 30 pages) **[read]**: sections
  1–4 read in full, 5–10 by heading and the one theorem. This is the authors' own restatement of the
  2000 paper and is the version to cite.
  * `Interface_nondep := (C : Set) × (R : C → Set)`. The paper notes that the 2000 paper said "world"
    and that "interface" is now preferred.
  * Client-side programs: `IO` with `elim : IO → F(IO)` for `F(X) = (c : C) × ((r : R(c)) → X)`,
    introduced by `Coiter`; `IO` is a weakly final `F`-coalgebra. Equality is bisimilarity.
  * Dependent interface: `S : Set`, `C : S → Set`, `R : (s : S, c : C(s)) → Set`,
    `n : (s : S, c : C(s), r : R(s, c)) → S`, and
    `F(X, s) := (c : C(s)) × ((r : R(s, c)) → X(n(s, c, r)))`, with `IO : S → Set`.
    Motivating examples: windows that open and close; a connection that may fail to open.
  * **Server-side programs** (§4): the same construction for
    `F(X) = (c : C) → ((r : R(c)) × X)`, and dependently
    `F(X, s) = (c : C(s)) → ((r : R(s, c)) × X(n(s, c, r)))`. The example is a GUI event handler.
  * A footnote observes that `IO` appears as a coalgebra, not an algebra, because running a program
    needs only `elim`; an inductive `IO` could not hold non-well-founded programs.
  * The one theorem (§7): adding guarded recursion in its original equational form makes equality,
    hence type checking, undecidable. The rest is rules (coiteration, corecursion, monadic variants).
  * Intensional Martin-Löf type theory extended by rules for weakly final coalgebras; consistency by
    a model is discussed, not mechanized here.
* **Hancock, Setzer, "Interactive Programs in Dependent Type Theory"** (CSL 2000) **[read-f]**; host
  `csetzer.github.io` still refused, Springer copy not reachable:
  * A world is `⟨C, R⟩`. `IO_w A` with `leaf : A → IO_w A`, `do : (c : C) → (R c → IO_w A) → IO_w A`.
  * Monad: `η a = leaf a`; `leaf a ∗ q = q a`; `do c p ∗ q = do c (λx. p x ∗ q)`.
  * `redirect (leaf a) q = leaf a`; `redirect (do c p) q = (q c)⁻ ∗ λr. redirect (p r) q`: one world
    interpreted in another, with at least one low-level command per high-level one.
  * Theorem 3.3: the monad laws up to bisimilarity. A normalising variant builds `while` into the type.
* **Michelbrink, Setzer, "State Dependent IO-Monads in Type Theory"** (2004) **[read-f]**, same host;
  cited as reference 17 of the 2005 paper:
  * `F X (s) = Σ c : C(s). Π r : R(s, c). X(n(s, c, r))`; IO is its weakly final coalgebra.
  * Theorem 1: the final coalgebra exists (in ZF, for consistency). Theorems 2–4: unit and
    associativity laws up to bisimulation. The paper says Section 6 was checked in Agda.
* **Hancock, Hyvernat, "Programming interfaces and basic topology"** (arXiv:0905.4063; 55 pages)
  **[read]**: Defs. 4–6, 8, 9, 11, 13; Props. 3–9; Lemmas 4.1, 5.1, 5.2; §4.5 (clients and servers)
  and §4.6 (tensor, product) read line by line. Sections 3 and 6 (predicate transformers in general;
  basic topology) by statement only.
  * Def. 4: an interaction structure `w : S → Fam²(S′)`: `w.A : S → Set`,
    `w.D : (Π s ∈ S) w.A(s) → Set`, `w.n ∈ (Π s ∈ S, a ∈ w.A(s)) w.D(s, a) → S′`; `s[a/d]` for the next state.
  * Def. 5: `s ε w°(U) ⇔ ∃a ∈ A(s) ∀d ∈ D(s, a). s[a/d] ε U` (angelic);
    `s ε w•(U) ⇔ ∀a ∈ A(s) ∃d ∈ D(s, a). s[a/d] ε U` (demonic). Lemma 4.1: `w• = (w⊥)°`.
  * Def. 8: sequential composition `w₁ ; w₂`, whose commands are `(Σ a₁) (Π d₁) A₂(s[a₁/d₁])`, a
    command and a continuation choosing the next command; unit `skip`.
  * Def. 9: `w*`, a least fixpoint. `w*.A(s)` has `exit` and `call(a, f)` with
    `f ∈ (Π d ∈ D(s, a)) X(s[a/d])`: a well-founded **client** program. Its responses
    `nil | cons(d, d′)` are what the paper calls a run, log, trace or history. Prop. 4: `w*° = w°*`.
  * Def. 11: `w∞`, a greatest fixpoint, `(ν X)(λ s)(Σ a ∈ A(s))(Π d ∈ D(s, a)) X(s[a/d])`. Prop. 5.
  * §4.5: a client program is a constructive proof of `Init ◁_w Goal`; a server program maintains an
    invariant. One passage notes that a server may process several transactions at once provided
    they *appear* to take place in a total order.
  * §4.6: synchronous tensor, `(w₁ ⊗ w₂).A = A₁ × A₂`, `.D = D₁ × D₂`, both states move
    "simultaneously and atomically"; the paper's names for it are "ganging" and "lock-step
    synchronization". Angelic product: the Angel issues a command in one of the two.
  * Def. 13: `R ⊆ S_h × S_l` is a linear simulation if `(s_h, s_l) ε R` implies
    `∀a_h ∃a_l ∀d_l ∃d_h. (s_h[a_h/d_h], s_l[a_l/d_l]) ε R`. Prop. 6: equivalently
    `⟨R~⟩ ; w_h ⊆ w_l ; ⟨R~⟩` (one direction "requires the use of equality"). Prop. 8: the category
    `LinSim`. Lemma 5.2: the image of a high-level invariant is a low-level invariant.
  * Prop. 9: `*` is a monad on `LinSim`; its Kleisli category `GenSim` has as morphisms the linear
    simulations `w_h ⊸ w_l*`: one high-level step answered by a whole low-level program.
  * Constructive status (p. 5): definitions and proofs checked in Agda, scripts at Hyvernat's page;
    predicative type theory with propositional equality added; the authors say they relax
    predicativity at points and occasionally argue classically for comparison.

Correspondence table for 4.5:

| design piece | their object | relation | exact statement |
|---|---|---|---|
| protocol | interface `(C, R)` (2000: "world") | same | — |
| protocol where a port may only get answers to its own requests | interface `(S, C, R, n)` | same | commands depend on a state that the response updates |
| plan | `IO_w A` (inductive), `w*`; coinductively, the weakly final coalgebra of `(c : C) × (R c → X)` | same | `leaf`/`do`; `exit`/`call` |
| world, server | weakly final coalgebra of `(c : C) → (R c × X)`; `w∞` | same | Setzer–Hancock §4 |
| a log of one run | an element of `w*.D(s, p)` | same | "run, log, trace, or history", finite by construction |
| a tuner or adapter between worlds | `redirect`; a simulation | same idea | a high-level world implemented by programs over a low-level one |
| in-order adapter as a refinement | general simulation (one step to many) | the right *kind* of statement **[mine]** | "`Ordered` simulates the FIFO world over the racing world" would be a general simulation; nobody states it |
| independent asks, read as one joint request | synchronous tensor | same as PolyFun's `.both`, not as the design | "lock-step synchronization": both answers at once |
| invariants on machines | invariants of `w°` | analogy | — |

---

## 5. Three objects that were being called "the machine"

### 5.1 The distinction

For a protocol `P` with requests `Req` and answers `Ans r`:

| object | type | in Poly | PolyFun | Aberlé | design |
|---|---|---|---|---|---|
| plan as a machine | `S → A + Σ r. (Ans r → S)` | lens `S·y^S → P + A` | `DynComputation P α A` | none | what `plan!` generates |
| world | `(r : Req) → S → Ans r × S` | lens `S·y^S → [P, y]` | `Responder S P` | `Mealy P` | `impl World`, a bin |
| logic machine | `S → T → S × List R` | lens `S·y^S → [T·y, (List R)·y]` | `Responder S (T·y^(List R))` | none | `BlackboxMachine`, a port |

* The first two are dual: a plan-machine *exposes a request and waits for its answer* (Moore-shaped
  over `P`); a world *waits for a request and gives its answer* (Mealy-shaped). Running one against
  the other is `Poly.Run.Machine.machine-runs-plan`, PolyFun's `runFree`, Aberlé's `run-mealy`.
* The crate's logic machine is the third. It is Mealy-shaped in the classical sense: an arrival in,
  requests out. Seen from Poly it is an *answerer* for the interface "question `T`, reply `List R`".
  With one request in flight it is equivalent to a plan-machine; with many in flight it is not a
  `P`-coalgebra at all, because the arrival that comes next is not the answer to "the" exposed
  request. That gap is what `Ordered`, `Raced` and `Keyed` manage, and it is why no source above has
  them.
* So "this relates to Moore and Mealy machines in Poly" is true in a precise way: plans are
  Moore-type systems over `P`, worlds and logic are Mealy-type, i.e. systems over an internal hom.

### 5.2 Where each of the design's four ideas sits

| idea | closest stated mathematics | status |
|---|---|---|
| independent asks as a product | `⊗` (Niu–Spivak), synchronous tensor (Hancock–Hyvernat), `∥` and lockstep `parallel` (Aberlé, PolyFun) | the *result* is the product; the *asynchrony with hidden arrival order* is in none of them |
| `each!` as traverse | iterated product | not found |
| `first!` as a sum | scheduler choice in `Concurrent.Spec` | analogy only |
| `query` / `command` | `ActionsCommute` (PolyFun, two-party layer); affineness (Aberlé, a different mechanism) | definition exists; the barrier theorem does not |

---

## 6. Yoneda, co-Yoneda, defunctionalization: the argument

### 6.0 Sources read for this section

| source | mark | what it states that I use |
|---|---|---|
| Reynolds, "Definitional Interpreters for Higher-Order Programming Languages" (1972; 1998 reprint, 35 pages) | [read] §6–8 | §6 "Elimination of Higher-Order Functions": the function set `FUNVAL` becomes a union of record sets, "one set for each lambda expression", fields holding the global variables, with a new function `apply` such that `apply(f_new, a)` gives what `f_old(a)` gave. §7: the set `CONT` is treated "in the same way" (`FIN`, `EVOPN`, `APFUN`, `BRANCH`, function `cont`). No proof: the step is "informally justified". §8: the functions were replaced "by representations that were correct, but not unique"; another choice gives "an equivalent but quite different interpreter". |
| nLab, "defunctionalization" (whole page, revision of 2021-10-26) | [read] | `Defun(A,B)` is a coproduct over the lambda abstractions that appear in the program, each summand the product of its free-variable types, with `eval : Defun(A,B) × A → B`. It is "typically not a true function space": it lacks arbitrary abstractions and does not equate equal ones, so it violates existence and uniqueness. Separately: under the solution-set condition the coproduct `∐ C_i` "is a weak internal hom", recovered into the internal hom by a coequalizer, and that coproduct is "strongly reminiscent" of `Defun(A,B)`. The page's only reference is Reynolds. |
| Boisseau, Gibbons, "What You Needa Know about Yoneda" (ICFP 2018, 27 pages) | [read] §1 and §3.4 | `Yo f a = ∀r. (a → r) → f r ≅ f a`; at `f = Id` this is the CPS representation, and correctness of the CPS transformation "boils down to this special case". `CoYo f r = ∃a. f a × (a → r) ≅ f r` for a functor `f`; "Even if f is not a functor, CoYo f is", used to make a GADT of commands a functor. Closure conversion of `a → b` yields `a → ∃e. e × (e → b)`, that is `a → CoYo Id b` (citing New 2017). Defunctionalization is not mentioned. |
| `kan-extensions`, `Data.Functor.Coyoneda` (module header and the `Coyoneda`/`Lan` part) | [read] | `data Coyoneda f a where Coyoneda :: (b -> a) -> f b -> Coyoneda f a`. For a functor `f` it "is naturally isomorphic to `f`". It "is always a functor, even if `f` is not", and then it is the left Kan extension not along `Identity` but "along the inclusion functor from the discrete subcategory". |
| Hinze, "Kan Extensions for Program Optimisation" (39 pages) | [read] §1, §6.3, §7.3, §9 and the section list | "continuations are an implementation of … a right Kan extension"; the codensity monad; the improved monad is *not* isomorphic to the original, `M a` is instead `∀z. (a → R z) → R z`; the free monad's Kan form is its Church representation (§7.3); Yoneda is one proof step (§6.3). §9: a left Kan extension "can be seen as a generalised existential type". No defunctionalization, no Reynolds. |
| Gibbons, "Continuation-Passing Style, Defunctionalization, Accumulations, and Associativity" (28 pages) | [read] §1–2 and grep | defunctionalized continuations are justified "by data refinement" with an abstraction function back to functions; collapsing the data to an accumulator is "valid only because of associativity". No Yoneda, no Cayley. |
| Huang, Yallop, "Defunctionalization with Dependent Types" (30 pages) | [read] statements only | Def. 3.3 (translation), Lemma 3.14 (reduction sequences preserved), Cor. 3.15 (correctness at ground types), Thm. 3.18 (type preservation). Hand proofs. No categorical semantics. |
| Danvy, Nielsen, "Defunctionalization at Work" (BRICS RS-01-23) | [read-f] | whole-program transformation; one constructor per abstraction; `apply`; defunctionalized continuations are stacks or evaluation contexts; defunctionalizing a Church-encoded structure recovers the structure. Correctness credited to Nielsen and to Banerjee–Heintze–Riecke. |
| Pottier, Gauthier, "Polymorphic typed defunctionalization and concretization" | [read-f], about 90% | `⟦τ₁ → τ₂⟧ = Arrow ⟦τ₁⟧ ⟦τ₂⟧`, a GADT; `apply : ∀α₁ α₂. Arrow α₁ α₂ → α₁ → α₂`. Thm. 4.3 type preservation. Thm. 5.5: `p` and `⟦p⟧` diverge together and converge together, by a simulation. |
| Max New, "Closure Conversion as CoYoneda" (PRL blog, 2017) | [read-f] | the post Boisseau–Gibbons cite. Its content as they report it is in their row above. |
| Baez and Stay, "The Continuation Passing Transform and the Yoneda Embedding" (2008) | [read-f] | cited by Boisseau–Gibbons as [Stay 2008] for the CPS reading. |
| Milewski, "The Yoneda Lemma" (2015) | [read-f] | `forall r. (a -> r) -> r ≅ a` as CPS. Superseded here by Boisseau–Gibbons. |
| Kiselyov, Ishii, "Freer Monads, More Extensible Effects" | [read-f] | `data Lan g a where FMap :: (x → a) → g x → Lan g a`; `FFree g = Free (Lan g)`, as a derivation credited to Fiore. |

The four that carry an argument below (Reynolds, nLab, Boisseau–Gibbons, the `Coyoneda` module) are
all **[read]**. Nothing in 6.1–6.3 now rests on a **[read-f]** source alone, except the theorem
number "Pottier–Gauthier Thm. 5.5" and the attribution of the freer derivation to Kiselyov–Ishii.

### 6.1 (a) "A continuation is determined by its values, and a machine step is a lens"

Split it.

**"A machine step is a lens": theorem, an instance of Yoneda for Poly.** Statement:

```
Poly(S·y^S, P)  ≅  Π_{s:S} Poly(y^S, P)      -- S·y^S = Σ_{s:S} y^S is a coproduct in Poly
                ≅  Π_{s:S} P(S)               -- Yoneda: Poly(y^S, P) ≅ P(S)
                =  S → Σ_{r:Req} (Ans r → S)  -- a coalgebra
```

Sources: Niu–Spivak `prop.lens-prod-sum` with `p := S·y^S` and `def.gen_moore`; Spivak 2020 Prop. 3.1;
PolyFun `Lens.equivPiObj` and `DynSystem` (there by definition); `Poly.Moore.moore-to`,
`Poly.Moore.moore-from`, `Poly.Moore.moore-from-to`, `Poly.Moore.moore-to-from`. In the
positions-and-directions encoding both round trips are `refl`, so in Agda or Lean the "Yoneda" has
already been spent in choosing the encoding. The content returns only if a lens is *defined* as a
natural transformation, as in the book; then it is `Poly.nat-is-lens` / `existsUnique_mapObj`, and
naturality must be assumed.

**"One suspended ask is a lens `y^X → P`": theorem, Yoneda for Poly verbatim.** An element
`(r, k) ∈ ⟦P⟧X` is the same as a lens `y^X → P`: position `tt ↦ r`, direction `a ↦ k a`. This is
`exc.poly_morph_yoneda`, `fromPurePowerEquiv`, `Poly.yoneda-lens-to`, `Poly.yoneda-lens-from`,
`Poly.yoneda-lens-to-from`, `Poly.yoneda-lens-from-to`.

**"A continuation `Answer r → Plan` is determined by its values": not Yoneda.** That sentence is
function extensionality, or just what a function is. Yoneda says something else and stronger:

```
(∀X. (A → X) → P X, natural in X)  ≅  P A          -- value at X := A, f := id
(∀X. (A → X) → X,   natural in X)  ≅  A            -- the case P = y
```

Reading: a consumer of a continuation that is *generic in the continuation's result* can do nothing
but apply it to one fixed answer (`Poly.only-apply`), or, for general `P`, ask one fixed request and
post-compose. That is a fact about drivers, and it is the CPS isomorphism (Boisseau–Gibbons §3.4).
Hypothesis: naturality. In Agda it is an explicit premise (`Natural α`); it is not derivable.
It does not apply to a plan's own continuation `Ans r → Plan`, whose result type is fixed.

### 6.2 (b) "Freer monad = co-Yoneda applied to the signature"

**The theorem that is true.** Let `E : |Set| → Set` be a request signature with no functor action
(a GADT: `E A` is the set of requests whose answer has type `A`). Let `J : |Set| ↪ Set` be the
inclusion of the discrete category. The pointwise left Kan extension is

```
(Lan_J E)(X) = ∫^{A ∈ |Set|} E A × Set(A, X) = Σ_A E A × (A → X)
```

(a coend over a discrete category is a sum). This is the extension of the polynomial with positions
`Σ_A E A` and directions `A` at `(A, e)`. Then `Freer E = Free (Lan_J E)`. Sources: the
`kan-extensions` documentation (discrete-subcategory remark) **[read]**; Boisseau–Gibbons's "co-Yoneda
trick" for a GADT of commands **[read]**; Kiselyov–Ishii §2.4 for `Free (Lan g)` **[read-f]**; the
pointwise formula is Mac Lane X.4 **[recall]**.

**What "co-Yoneda" adds.** The co-Yoneda *lemma* is the isomorphism `Lan_Id F ≅ F` for a functor
`F`. It says the construction is harmless when the signature is already a functor. The freer
construction is the Kan *formula* used at a non-functor; calling that "the co-Yoneda lemma" is loose.

**Relevance to the design.** It is the right theorem for *why a plan node is a request paired with a
continuation*: the `protocol!` lines `Price(Sku) -> u64` are a signature `E`, and the protocol
polynomial is `Lan_J E`. In container form (`Pos`, `Dir`) this step is invisible: a container *is*
the Kan-extended presentation, so `Poly.agda` needs no lemma for it. It is the wrong theorem for
"the state is data": the Kan extension keeps the continuation `A → X` as a function.

Verdict: theorem (standard), correctly located, but it answers a different question.

### 6.3 (c) Is defunctionalization an instance of any of these?

**No. It is a choice of a weak representation, justified by a simulation.** The argument:

1. *Closure conversion is co-Yoneda.* The closure conversion of `a → b` is `a → ∃e. e × (e → b)`,
   that is `a → CoYo Id b`, and `CoYo Id b ≅ b` (Boisseau–Gibbons §3.4, reporting New 2017). This is
   an isomorphism: the existential package has exactly the information of the result, because the
   environment type is hidden and quantified.
2. *Defunctionalization instantiates the existential with one concrete sum.* It replaces `∃Γ` by
   `Defun(A, B) = Σ_{ℓ ∈ lambdas of the program} Env_ℓ` and the code component by the single
   function `apply : Defun(A, B) × A → B` (Reynolds §6; Danvy–Nielsen; Pottier–Gauthier's `Arrow`).
   Each constructor is one witness `(Env_ℓ, env, code_ℓ)` of the existential; `apply` curried is the
   map `Defun(A, B) → (A → B)`.
3. *That map is not an isomorphism.* It is not surjective (only the program's lambdas are there) and
   not injective (two closures with the same behaviour stay different). nLab says exactly this. It
   then compares `Defun(A,B)` to the solution-set coproduct, which *is* a weak internal hom, and
   stops at "strongly reminiscent". The comparison cannot be an identity: a weak internal hom still
   has existence of factorizations, and `Defun` has it only for the functions the program builds
   **[mine]**. Reynolds had the same point in 1972: the representations are correct, not unique.
4. *So its correctness cannot be an isomorphism theorem*, and in the literature it is not: it is a
   simulation or a preservation-of-observations theorem (Pottier–Gauthier Thm. 5.5; Huang–Yallop
   Cor. 3.15; Nielsen; Banerjee et al.), or a data refinement with an abstraction function (Gibbons).

Checked against the three candidates in the question:

| candidate | verdict | why |
|---|---|---|
| Yoneda (`∀X.(A→X)→PX ≅ PA`) | false | needs a result-polymorphic consumer; a plan's continuation has a fixed result; and the conclusion is an isomorphism, which defunctionalization is not |
| co-Yoneda / coend | adjacent, not it | co-Yoneda is *closure conversion*. Defunctionalization is the step after: pick a finite cover of the coend. |
| left Kan extension | false | `Lan` keeps the function `A → X` |
| weak internal hom (weakly universal for `− × A → B`) | close, not exact | nLab draws the comparison and does not assert it; `Defun` lacks existence for maps outside the program |
| a chosen representation with an abstraction map, correct and not unique | **yes** | Reynolds §8; Gibbons ("data refinement"); the image of `apply` is the set of functions the program builds **[mine]** |

**One true bridge, limited to a special case [mine; Hinze §7.3 [read], Danvy–Nielsen §2 [read-f]].**
If the higher-order value is itself a Yoneda or Church encoding (`∀R. (A → R) → R`, or the Church
form of a data type), then Yoneda (resp. the initial-algebra property, under parametricity) says the
type is isomorphic to first-order data, and defunctionalizing recovers that data. There
defunctionalization computes one direction of a Yoneda-style isomorphism. Danvy and Nielsen show
this by examples and claim no general theorem. A plan's continuation is not of that form.

**What the right statement is, in Poly.** For a protocol `P` and result `A`:

* `Free P A` with `out : Free P A → A + ⟦P⟧(Free P A)` (Lambek, `lambek-*`) is a coalgebra whose
  state holds functions.
* A defunctionalized plan is another coalgebra `step : St → A + ⟦P⟧ St`, with `St = Code × Env`
  first-order, and a map `decode : St → Free P A` commuting with `step` and `out`.
* Correctness: `decode` is a coalgebra morphism, hence a simulation, hence the two have the same
  behaviour and give the same result against every world. PolyFun: `implements_of_isSimulation`,
  `behavior_coalgHom`. Agda: `Defun.code-simulates`, `Defun.code-runs`.
* `decode` is in general neither injective nor surjective. That is the "correct, not unique" fact of
  step 3, relocated: `Code × Env` covers the continuations *this plan* can reach.
* The universal property in play is the terminal coalgebra (or initiality of `Free`), not
  representability.

So "the plan's state is data" is a coalgebra-morphism statement. The Yoneda lemma's part is to let
that coalgebra be called a lens, and (for drivers generic in the result) to say a driver can only
feed the continuation one answer.

---

## 7. For the Agda effort

### 7.1 Cite

| for | cite | how firmly |
|---|---|---|
| Yoneda for Poly; lens = natural transformation | Niu–Spivak Lemma 1.10, the exercise after Def. 3.1, Prop. 3.6, §3.7; PolyFun `Lens/Yoneda.lean` | proved on paper; mechanized |
| machine = lens `S·y^S → p` = coalgebra | Niu–Spivak Def. 4.x (`def.gen_moore`); Spivak 2020 Prop. 3.1; PolyFun `DynSystem` | definition |
| world = system over `[P, y]`; logic machine = system over `[T·y, (List R)·y]` | Niu–Spivak §4.5 closure formula; PolyFun `Responder.equivStateful` | the instances are **[mine]** |
| free monad on a polynomial, as free `◁`-monoid | Libkind–Spivak Thm. 2.11; PolyFun `FreeP.homEquiv`, `liftMHom_unique` | paper; mechanized |
| cofree comonoid classifies behaviour | Niu–Spivak `thm.cofree`; PolyFun `CofreeP.homEquiv`, `cofreeMate_*` | paper; mechanized (hom-set form) |
| plan = client-side program, world = server-side program, as coalgebras of two dual functors; state-dependent interface | Setzer–Hancock 2005 (§2–4); Hancock–Hyvernat Defs. 4, 9, 11 | paper; Hancock–Hyvernat checked in Agda |
| `redirect`, monad laws up to bisimilarity | Hancock–Setzer 2000; Michelbrink–Setzer 2004 | [read-f] only |
| parallel sum is symmetric monoidal; lockstep respects it | **PolyFun** `Free/Parallel.lean` (not Aberlé, who asserts) | mechanized |
| interchange fails on terms | PolyFun `handler_parallel_comp_fails` | mechanized |
| what "commute" must mean | PolyFun `ActionsCommute` | definition |
| CPS = Yoneda at `Id`; closure conversion = co-Yoneda at `Id`; `CoYo` of a non-functor | Boisseau–Gibbons, ICFP 2018, §3.4 | refereed, one paragraph each |
| defunctionalized type fails existence and uniqueness; resembles a weak internal hom | nLab "defunctionalization" | wiki; a comparison, not a theorem |
| defunctionalized representations are "correct, but not unique" | Reynolds 1972, §8 | the original source |
| correctness of defunctionalization is a simulation | Pottier–Gauthier Thm. 5.5; Reynolds for the origin | paper |
| freer = `Free ∘ Lan` along the discrete inclusion | `kan-extensions` `Coyoneda` docs; Kiselyov–Ishii §2.4 [read-f] | documentation; a derivation, not a theorem |

Do not cite Aberlé's Appendix A for any law, nor his Section 7 for any functoriality. Cite him for the
definitions (`∥`, `bothProg`, `Mealy`, `prog→mealy`) and for Theorem 3.1 and Propositions 6.2, 6.3,
which are Agda terms.

### 7.2 Port (statements)

1. `ActionsCommute`, as the meaning of `query`. For a world `answer : Req → D → Ans × D` it reads
   **[mine]**: for requests `q₁ q₂` and every `k : Ans → Ans → D → X`,
   `let (a₁, d₁) = answer q₁ d; (a₂, d₂) = answer q₂ d₁ in k a₁ a₂ d₂`
   equals the same with the two calls swapped. Compare with `Plans.Core.QueriesCommute`; they
   should be equal, and the port is a cross-check that `QC` covers answers and state.
2. `runFree_parallel`: for two worlds with separate state, the lockstep product of two plans gives
   the pair of the two results and the pair of final states. This is the "separate services" case of
   `Plans.Core.Sound.exec-is-seq` and needs no commutation hypothesis.
3. `handler_parallel_comp_fails` as a refutation module, with the four handlers above. It documents
   why interchange is stated after interpretation.
4. `Implements` and `implements_of_isSimulation`, in fuel form: `Defun.code-simulates` is the
   instance. Add `ObsEq.of_implements`: two machines for the same plan agree (the hand-written
   checkout table and the `plan!` output).
5. `seqComp` with `State = S₁ ⊎ S₂` and `denote_seqComp`: the model of `call!`. Then
   `seqComp_assoc_obsEq`, up to behaviour only.
6. `parallel_comm`, `parallel_assoc`, unit laws for the product of plans (inductive proofs; pointwise
   equality replaces `funext`).
7. `existsUnique_mapObj` is already `Poly.nat-is-lens`. Add the statement of its universe
   restriction in a comment.
8. From Michelbrink–Setzer: the indexed interface `(S, C, R, n)` as the model for "an ordered port
   is given only answers to its own requests".

### 7.3 Prove itself (found in none of the sources)

* The in-order adapter (`Ordered.run-ref`, `Ordered.NoFeedback.map-async-is-map`), and its
  statement as a **general simulation** in Hancock–Hyvernat's sense: the adapter over a racing
  world simulates the FIFO world.
* Interchange after interpretation **[mine]**: for worlds whose left and right actions satisfy
  `ActionsCommute`, interpreting `(g₁ ∥ g₂) ∘ (f₁ ∥ f₂)` and `(g₁ ∘ f₁) ∥ (g₂ ∘ f₂)` gives the same
  result. PolyFun says such a law needs a discipline and does not state it.
* Schedule independence for n requests in flight with a barrier (`Plans.Core.Sound.exec-is-seq`,
  `Plans.Logged.commands-in-program-order`). PolyFun's nearest result is for two schedules of a
  two-party tree.
* That lockstep and "release everything, answers in any order, read in program order" agree under
  `QC`. No source models the second.
* The contract lattice and admission (`Spine.typing-sound`).
* `first!` with a log and replay (`Race.Loop.live-is-replay`); divergence detection.
* Cancellation (`Cancel.*`).
* That `Code × Env` is comparable and storable (`Defun.Comparable.eq-sound`). No source states
  "the state is first-order" as a theorem.

### 7.4 Constructive status, summary

| result | where | axioms / flags |
|---|---|---|
| Yoneda for Poly, lens = family of elements | PolyFun | `rfl`; components at one universe |
| nat. transformation = lens | PolyFun | naturality hypothesis; no classical step seen |
| `FreeM` laws, parallel laws, counterexample | PolyFun | induction and `funext`; the counterexample by `cases` on two different root constructors |
| `Implements`, `denote_seqComp`, behaviour | PolyFun | Mathlib M-type; equality of coinductive values |
| forward simulation, safety transfer | PolyFun | `Classical.choose` |
| whole repo | PolyFun | allowed: `propext`, `Classical.choice`, `Quot.sound`; zero `sorry` by policy; not rebuilt by me |
| Aberlé's `cpv` | Agda (listing in the paper only; no source file published) | `--without-K --guardedness`, no `--safe`, no postulates; categorical claims not in the code; concurrency code not in the listing |
| Hancock–Hyvernat | Agda (stated, p. 5) | predicative with equality added; Prop. 6 (2⇒1) needs equality; some remarks are classical |
| Setzer–Hancock 2005 | none | rules added to intensional type theory; weakly final, so uniqueness is not assumed |
| Michelbrink–Setzer | Agda (stated, one section) | weakly final coalgebras added by rules |
| Niu–Spivak, Spivak, Libkind–Spivak | paper | — |
| the Agda effort | Agda | `--without-K --safe`; naturality as a premise; fuel in place of coinduction |

## 8. Not done

* Still read only through the fetch tool, because their hosts are refused or do not resolve and no
  copy was found on an allowed host: Hancock–Setzer CSL 2000 and Michelbrink–Setzer 2004
  (`csetzer.github.io`; the Springer PDF endpoint also failed); Danvy–Nielsen (`brics.dk`);
  Pottier–Gauthier (`cambium.inria.fr` does not resolve, `gallium`/`pauillac` refused, HAL search
  blocks robots and its API host is refused); Kiselyov–Ishii (`okmij.org`); New's post
  (`prl.khoury.northeastern.edu`); Baez–Stay (`golem.ph.utexas.edu`); Milewski (`bartoszmilewski.com`).
  For Hancock–Setzer the authors' own 2005 restatement was read instead; for New, Baez–Stay and
  Milewski the refereed Boisseau–Gibbons paragraph that cites them was read instead.
* Read directly but not cover to cover: Hancock–Hyvernat §3 and §6; Libkind–Spivak's appendices;
  Hinze §2–5; Gibbons §3–5; Huang–Yallop's proofs; Spivak 2026 beyond the cited statements;
  Reynolds §1–5; the dependent half of Aberlé's Appendix D.
* PolyFun: not built; `Lens/Basic`, `PFunctor/Basic`, `Free/Path`, `Free/Replicate`, `ITree/*`,
  `Wiring*`, `PatternRunsOnMatter/*` and most of `Concurrent/*` proof bodies not read.
* Poly book: about 1,900 of 19,900 source lines read in context; the arXiv edition checked by grep
  and at the cited statements; the printed 2025 edition not seen.
* Nielsen's and Banerjee et al.'s correctness proofs: not read, cited through Danvy–Nielsen.
* No refereed paper stating *defunctionalization* categorically was found (Boisseau–Gibbons covers
  CPS and closure conversion only). Searches run: "defunctionalization
  categorical semantics Yoneda OR coend OR Kan extension closure conversion"; "defunctionalization
  Yoneda lemma continuation-passing style Reynolds"; "defunctionalization category theory apply
  internal hom weakly OR refunctionalization adjunction". The nLab page is what exists.

## 9. Sources

* PolyFun: https://github.com/Verified-zkEVM/PolyFun (commit 7773162)
* Poly book source: https://github.com/ToposInstitute/poly (commit f9d60e9)
* Aberlé: https://arxiv.org/abs/2604.01303 , https://arxiv.org/html/2604.01303 , https://arxiv.org/pdf/2604.01303
* Spivak, Poly: an abundant categorical setting: https://arxiv.org/pdf/2005.01894
* Spivak, Learners' Languages: https://arxiv.org/pdf/2103.01189
* Libkind, Spivak, Pattern Runs on Matter: https://arxiv.org/pdf/2404.16321
* Spivak, Interactions that reshape the interfaces: https://arxiv.org/abs/2602.17917 , https://arxiv.org/pdf/2602.17917v1
* Setzer, Hancock, Interactive Programs and Weakly Final Coalgebras (Dagstuhl 04381): https://drops.dagstuhl.de/storage/16dagstuhl-seminar-proceedings/dsp-vol04381/DagSemProc.04381.2/DagSemProc.04381.2.pdf
* Boisseau, Gibbons, What You Needa Know about Yoneda: https://www.cs.ox.ac.uk/jeremy.gibbons/publications/proyo.pdf
* Niu, Spivak, arXiv edition of the book: https://arxiv.org/pdf/2312.00990
* Aberlé, TeX source: https://arxiv.org/e-print/2604.01303 ; Libkind–Spivak, TeX source: https://arxiv.org/e-print/2404.16321
* Hancock, Setzer, Interactive Programs in Dependent Type Theory: https://csetzer.github.io/articles/iopreprint.pdf
* Michelbrink, Setzer, State Dependent IO-Monads in Type Theory: https://csetzer.github.io/articles/michelbrinksetzer2004.pdf
* Hancock, Hyvernat, Programming interfaces and basic topology: https://arxiv.org/pdf/0905.4063
* Reynolds, Definitional Interpreters: https://homepages.inf.ed.ac.uk/wadler/papers/papers-we-love/reynolds-definitional-interpreters-1998.pdf
* Danvy, Nielsen, Defunctionalization at Work: https://www.brics.dk/RS/01/23/BRICS-RS-01-23.pdf
* Pottier, Gauthier: http://cambium.inria.fr/~fpottier/publis/fpottier-gauthier-hosc.pdf
* Huang, Yallop: https://arxiv.org/pdf/2304.04574
* Gibbons: https://arxiv.org/pdf/2111.10413
* nLab, defunctionalization: https://ncatlab.org/nlab/show/defunctionalization
* New, Closure Conversion as CoYoneda: https://prl.khoury.northeastern.edu/blog/2017/08/28/closure-conversion-as-coyoneda
* Baez, Stay: https://classes.golem.ph.utexas.edu/category/2008/01/the_continuation_passing_trans.html
* Milewski, The Yoneda Lemma: https://bartoszmilewski.com/2015/09/01/the-yoneda-lemma/
* Hinze, Kan Extensions for Program Optimisation: https://www.cs.ox.ac.uk/ralf.hinze/Kan.pdf
* Kiselyov, Ishii, Freer Monads, More Extensible Effects: https://okmij.org/ftp/Haskell/extensible/more.pdf
* kan-extensions, Data.Functor.Coyoneda: https://hackage.haskell.org/package/kan-extensions-5.2.6/docs/src/Data.Functor.Coyoneda.html
* Failed to open: https://nforum.ncatlab.org/discussion/9337/ (moved), https://surface.syr.edu/… (Reynolds, other copy). Hosts still refused: see section 8.
