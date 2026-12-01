# Prior proofs, read in depth: what the sources state and prove

Written 2026-11-20, second pass. A first agent left a partial version of this file, written
when only GitHub could be downloaded. This pass re-cloned every repository, downloaded the
papers that are now reachable, read them as text, and re-checked every statement of the
partial file. Section 9 lists what was kept, fixed and discarded.

Follows `PRIOR-WORK.md` (the first survey), treated as a list of leads. Does not repeat
`PRIOR-POLY.md` or `PRIOR-EFFECTS.md` (Haxl, interaction trees, choice trees, Bahr and Hutton,
Program Adverbs, Poly are there). Design read from `effects-design.md`,
`effects-ports-report.md`, `plan-macro-report.md`; the crate at b75f54d, and the Agda effort
in its own corpus alongside it.

## 0. How to read this file

### Marks

| mark | meaning |
|---|---|
| **[read]** | I had the text itself today: a file in a clone, the LaTeX source, or a PDF converted with `pdftotext` (two scans by OCR). The ledger below says how much of each. |
| **[read-f]** | Read today only through the web fetch tool, which returns a model's extraction of the page, cuts at 100,000 characters, and garbles symbols. A **[read-f]** statement means "the extraction says the paper says". Theorem numbers are reliable; formulas less so. |
| **[mine]** | My inference. No source says it. |
| **[recall]** | Memory. Not checked today. |

Reachable by `curl`/`git` today: arxiv.org, hal.science, github.com, gitlab.mpi-sws.org,
drops.dagstuhl.de, cs.ox.ac.uk, homepages.inf.ed.ac.uk, simonmar.github.io,
adam.chlipala.net. Refused by the proxy (HTTP 403 on CONNECT): kestrel.edu, lambda.uta.edu,
brics.dk, tidsskrift.dk, cambium.inria.fr, satoss.uni.lu, webspace.science.uu.nl,
rfd.shared.oxide.computer, vorpus.org, docs.temporal.io, rntz.net, microsoft.com,
theses.gla.ac.uk, lkuper.github.io. link.springer.com answers, then redirects every PDF to
idp.springer.com, which is refused; so Springer chapters were not downloadable.

### Reading ledger

"Full" means every line. Where I read part, the lines are given. Line counts are of the
file in the clone, or of the `pdftotext -layout` output.

| source | what I read | mark |
|---|---|---|
| crate `src/execution.rs` (1,729 lines) | 1–200 in full; every `pub` declaration and the `OrderMetBy`/`And`/`Satisfies` impl lines after that | read |
| crate `agda/Square.agda` (344) | full | read |
| crate `agda/Meet.agda` (486), `Lattice.agda` (726), `Keyed.agda` (208) | header comments (1–60, 1–70, 1–40) and the list of top-level signatures of `Lattice` | read |
| agda-effects `Ordered` (303), `Defun` (146), `Race` (159), `Cancel` (149) | full | read |
| agda-effects `REPORT.md` | sections 1–8 (table cells cut at 400 characters) | read |
| Hydro, hydro-project/hydro b2c65c8 (2026-11-20) | `hydro_lean/Hydro/Grades.lean` (1,047) full; `hydro_lean/README.md` (66) full; `hydro_lean/Hydro/Order.lean` 1–40; `hydro_lang/src/live_collections/boundedness.rs` (82) full; `stream/mod.rs` 30–214 and the `fold` signature 1531–1553; `properties/mod.rs` 171–196, 1980–2009 and a grep of trait and struct names; `git log` of the paths. The other 44,000 lines of `hydro_lean` were **not** read. | read |
| Cubical Agda, agda/cubical 8f0a71b (2026-11-19) | `HITs/FiniteMultiset/Base.agda` (49) full; `HITs/ListedFiniteSet/Base.agda` 14–24, 70–78; signature lists of both `Properties.agda` and of `CountExtensionality.agda`; `FiniteMultiset/Properties.agda` 75–78; a grep for `postulate` and for "kuratowski" | read |
| Choudhury and Fiore's artifact, vikraman/generalised-species f3527fa (2022-07-28) | `set/MSet.agda` 1–60; `set/MSet/Universal.agda` 67–125; the `postulate` blocks of `set/QSet.agda`, `set/Perm.agda`; a grep of every `OPTIONS` line and `postulate` | read |
| Choudhury and Fiore, arXiv 2110.05412 (27 pages, 1,383 lines) | every numbered statement line of sections 2–6; section 7 (lines 762–862) in full; Table F.1. Proofs and sections 3–5 bodies not read. | read |
| mathlib4 49037fd (2026-11-20) | `Data/Multiset/Defs.lean` 65–70; `MapFold.lean` 220–256; `Fold.lean` 20–103 (all of the fold section); the statement list of `Data/Finset/Fold.lean` (231); `List/Perm/Basic.lean` 183–190; `Finset/NoncommProd.lean` 43–52, 80–84, 111–120, 245–250; `Finset/Lattice/Fold.lean` 40–41 | read |
| math-comp 1cf2337 (2026-11-19), `boot/bigop.v` (3,065) | the section outline of the whole file; `perm_big` with proof (1466–1475), `eq_big_idem` with proof (2166–2172), the statements of `big_undup`, `big_cat`; count of `Axiom`/`Admitted` (zero) | read |
| stdpp b4dc05b (2026-11-18) | `stdpp/fin_sets.v` 12–17, 288–330, 387–433; `list_monad.v` 826–848; `gmultiset.v` 673–716 | read |
| Frumin et al. artifact, nmvdw/HITs-Examples c6f756a (2017-10-11) | `FiniteSets/kuratowski/kuratowski_sets.v` 1–90 of 166; statement list of `list_representation/isomorphism.v`; a grep for `Axiom`/`Admitted` | read |
| Datafun sources, rntz/datafun 4effe54 | `icfp16/informally.tex` 119–140; `icfp16/typing-rules.tex` line 67 and 247 | read |
| Verdi, uwplse/verdi 7e1641b (2026-01-27) | `theories/Systems/SeqNum.v` (75) full; `SeqNumCorrect.v` (718): 1–268 full, every statement of 269–581, 582–718 full with proofs; `Core/Net.v` 370–389 (`step_dup`) | read |
| IronFleet, microsoft/Ironclad 2fe4dcd (2023-06-02) | `Protocol/SHT/SingleDelivery.i.dfy` (173) full; `Protocol/SHT/RefinementProof/InvDefs.i.dfy` 45–132, 160–233 of 233. `InvProof.i.dfy` (1,878) and `RefinementProof.i.dfy` (1,978) not read. | read |
| Ikebuchi et al. artifact, 3bd8f71 (2021-10-30) | `src/ClConv.v` (2,430): 1–125, 196–215, 266–272, 1267–1275, and the list of every `Lemma`/`Theorem`/`Definition`/`Hypothesis`; `src/Defun.v` (907): statement list and the `admit`s; `src/Example.v` 78–100; `_CoqProject`; a comment-depth scan of `TLS.v` | read |
| Ikebuchi et al., paper (31 pages, 1,641 lines) | 283–305, 650–700, 755–830, and a grep of the whole for bisimulation, termination, axioms | read |
| Kuper's dissertation sources, lkuper/dissertation 3be95ec (2017-10-10) | `latex_common/lambdaLVar-thms.tex` (117): statements of Independence, Strong Local Confluence, Determinism; `lambdaLVish-thms.tex` 164–182; `chapter5/results.tex` 16–24; greps for "frame rule", Coq, Agda, Redex | read |
| Bird, PRG-56 (40 pages, 1,588 lines; scan with OCR text layer) | grep of the whole for bag, set, Boom, idempotent, commutative, associative; lines 270–280 and 1552–1562 | read |
| Gibbons, "Calculating Functional Programs" (56 pages, 2,531 lines) | grep of the whole for Boom, bag, idempotent, commutative (no match) | read |
| Gibbons, "Comprehending Ringads" (20 pages, 881 lines) | lines 225–268 and 328–346 (sections 2.3 and 3.1) | read |
| Li and Lee, arXiv 2504.01141 (15 pages, 713 lines) | the list of all definitions and theorems; lines 234–335 (section 3) and 500–612 (5.6 to 6.5) in full | read |
| "Keeping CALM", arXiv 1901.01930 (9 pages) | a grep of every line with theorem, confluence, duplicate, idempotent, and those lines | read |
| Shapiro et al., "A comprehensive study of CRDTs", HAL inria-00555588 (51 pages) | lines 470–545 (section 2.3) | read |
| Gomes et al., arXiv 1707.01747 (28 pages) | lines 384–470 (sections 4.2–4.4) | read |
| Flo, arXiv 2411.08274 (30 pages, 1,588 lines) | the list of statements; 225–345, 405–480, 615–650 | read |
| Stream Types, arXiv 2307.09553 (81 pages) | the list of statements; 590–625; lines 1136–1140 | read |
| Joram and Veltri, LIPIcs ITP 2023 (19 pages) | abstract and a grep of the body | read |
| DBSP, arXiv 2203.16684 | grep only | read (grep) |
| Lee and Kang, arXiv 2607.18727v2 (26 pages, 1,381 lines) | 1–30, 296–345, 560–590, 736–765, 960–1060, and a grep of the whole | read |
| Huang and Yallop, arXiv 2304.04574 (30 pages) | the list of statements; 200–262, 900–925 | read |
| Reynolds, "Definitional Interpreters" (1998 reprint; 35 pages) | grep of the whole for defunctionalize, proof, correct; 1128–1142, 1232–1238 | read |
| Kahn and MacQueen 1977, HAL inria-00306565 (22-page scan with a poor OCR layer) | 400–422, 752–800 | read |
| Paulin-Mohring, HAL inria-00431806 (29 pages) | 36–72, 1196–1260, and a grep for axiom, operational, schedule | read |
| Abramsky, "A Generalized Kahn Principle", arXiv 1112.0427 (25 pages) | abstract and the statement lines | read (part) |
| Marlow, Newton, Peyton Jones, "A Monad for Deterministic Parallelism" (12 pages) | section 5.2 (left column, 370–400) | read |
| Musketeer, arXiv 2511.23283v2 (31 pages) | abstract; lines 452, 472–482, 520, 840–846, 967 | read |
| Gangamreddypalli, Enea, Qadeer, arXiv 2601.13341 (40 pages) | abstract; 896–915 | read |
| Netherite, arXiv 2103.00033 (14 pages) | the passages around "causally consistent commit" (raw lines 498–528, 556–568) | read |
| Temporal docs source, temporalio/documentation 9d8981c (2026-11-19) | `docs/encyclopedia/workflow/workflow-definition.mdx`, section "Deterministic constraints" (about 60 lines); `workflow-execution.mdx` 71–125 | read |
| Marlow, Peyton Jones, Moran, Reppy, PLDI 2001 (12 pages; unusable fonts, read by OCR at 200 dpi, 1,524 lines) | 452–495 (section 5.3), 1380–1410 (conclusion), a grep of the whole | read |
| Trio docs source, python-trio/trio c327959 | `docs/source/reference-core.rst`: "Cancellation semantics" and "Cancellation and primitive operations" (about 90 lines) | read |
| kotlinx.coroutines 7f4d6cf | `kotlinx-coroutines-core/common/src/CancellableContinuation.kt` 51–90 | read |
| CQS, arXiv 2111.12682 (53 pages, 3,152 lines) | lines 19–113 (abstract, introduction) and 286–486 (section 3) by grep context | read (part) |
| Drodt, arXiv 2610.06003; Li et al., arXiv 2610.09198 | abstracts and introductions | read (part) |
| Fegaras and Maier, TODS 2000 | three fetch queries (0–100,000 twice; 60,000–154,587 once) | read-f |
| Meertens, "Algorithmics" (1986) | one fetch query, first 100,000 of 129,240 characters | read-f |
| Bunkenburg, "The Boom Hierarchy" (1993) | **paper not reached**. Springer abstract page and a blog summary (Colyer 2014) | read-f (secondary) |
| Mamouras et al., "Data-Trace Types", PLDI 2019 | one fetch query | read-f |
| Hosabettu, Srivas, Gopalakrishnan, CAV 1999 | one fetch query of the publisher PDF | read-f |
| Badban et al., FAC 2005 | one fetch query, first 100,000 of 140,789 characters | read-f |
| Pottier and Gauthier; Nielsen RS-00-47 | one fetch query each | read-f |
| Lynch and Stark, "A Proof of the Kahn Principle for Input/Output Automata" | one fetch query | read-f |
| Burckhardt et al., Durable Functions with proofs | one fetch query, first 100,000 of 114,124 characters | read-f |
| Ramalingam and Vaswani, POPL 2013 | one fetch query | read-f |
| Tomé Cortiñas, Vassena, Russo, "Securing Asynchronous Exceptions" | one fetch query | read-f |
| Oxide RFD 397, RFD 400; N. J. Smith's notes | one fetch query each | read-f |
| Bierman et al., "Pause 'n' Play" | **paper not reached**. Springer abstract page only | read-f (abstract) |

Not read at all: Kahn 1974; Burch and Dill; Sawada and Hunt; Stenning's protocol and its
mechanizations; Chkliaev, Hooman, de Vink; Banerjee, Heintze, Riecke; Danvy and Nielsen;
LVish POPL 2014 as a paper (its theorems are in the dissertation); Bloom^L; Elizarov's
essays; core.async; withoutboats. Section 10 says what was tried.

---

## 1. The Boom hierarchy, monoid comprehensions, and typed stream contracts

### 1.1 The papers

**Meertens, "Algorithmics" (1986), section 5** [read-f].
* Structures are built from elements and a join. Imposing associativity gives sequences,
  then commutativity bags, then idempotence sets. The link between the laws and the
  structures is credited to Boom.
* The fold rule: the operator of a reduction must have at least the algebraic richness of
  the join that built the structure; for a map, the target join must be as rich as the
  source join.
* Ill-formed examples: a product over a set (it derives 2 = 4); counting a set.
* Section 5 defines no order between the structures. Section 6 has one operator that is
  associative and idempotent and not commutative (`x < y = x`); it is not turned into a
  structure.

**Bird, "An Introduction to the Theory of Lists" (PRG-56)** [read].
* Lists only. A reduction `⊕/` is permitted only for an associative `⊕` (line 275).
* Bags and sets occur once, in the closing paragraph (line 1558), as structures for which a
  similar theory would be appropriate.
* It is **not** a presentation of the hierarchy. The brief assumed it was.

**Gibbons, "Calculating Functional Programs"** [read: whole-text search]. No occurrence of
Boom, bag, idempotent or commutative. It does not contain the hierarchy.

**Gibbons, "Comprehending Ringads", sections 2.3 and 3.1** [read]. This is the Gibbons text
that states it.
* Sets, bags, lists (and trees) are the Boom hierarchy, cited to Backhouse 1988; the name is
  attributed to Stephen Spackman, for an idea of Hendrik Boom.
* The members differ in which of associativity, commutativity and idempotence the union has.
* The linear order of the familiar members is called a historical accident; "mobiles"
  (commutative, not associative; Uustalu 2015) are named as a member off the chain.
* The fold rule: for `reduce(⊕)` to be well defined, `⊕` "must satisfy all the laws that"
  the union does. Summing a set is the example of an undefined aggregation.
* Forgetful maps go from the poorer structure to the richer (bag to set). The other way
  (sorting a bag into a list) is not a monad morphism.
* No idempotent-and-ordered member; no order relation stated as such.

**Bunkenburg, "The Boom Hierarchy" (1993)**: paper not reached [read-f, secondary].
* The abstract: the family tree, list, bag, set; combining the laws in other ways gives more
  structures, "like mobiles"; the paper defines the extended hierarchy and applies reduce,
  map and filter to it.
* Colyer's summary: one bit per law (unit, associative, commutative, idempotent), 16
  combinations; lists are `1100`, sets `1111`.
* **[mine]** Code `1101` (unit, associative, idempotent, not commutative) is then a member of
  the extended hierarchy. It is the free band with unit. That is the corner
  `Square.not-a-band` says the crate's fourth corner is *not*. I could not confirm what the
  paper says about `1101`.

**Fegaras and Maier, "Optimizing Object Queries Using an Effective Calculus" (TODS 2000)**
[read-f]. The closest paper to `Satisfies` on the first two clauses.
* Section 2.1: a property set per monoid, `ψ(⊕) ⊆ {C, I}`; and `⊗ ⪯ ⊕ ≡ ψ(⊗) ⊆ ψ(⊕)`. So
  `++ ⪯ ⊎ ⪯ ∪`. The paper calls `⪯` a partial order. The word "lattice" does not occur.
* Section 2.2, Definition 2: `hom[⊕, ⊗](f)` from a collection monoid `⊕` to a monoid `⊗` is
  well formed only when `⊕ ⪯ ⊗`.
* Ill-formed: `hom[∪, +](λx. 1)` (cardinality of a set; it derives 1 = 2); set to list;
  `++{ x | x ← {1, 2} }`.
* Section 2.5, Figure 3, rule (T15): a comprehension is typed only if each generator's
  monoid is `⪯` the accumulator's.
* Non-commutative monoids must be anti-commutative, non-idempotent ones anti-idempotent, so
  that the property set is exact.
* **A fourth corner is there.** Section 5.3: the vector monoid is "idempotent but not
  commutative". Its merge keeps the right operand and adds the left operand's entries at
  indexes the right one lacks (last writer wins by index). So `ψ = {I}`, incomparable with
  bag's `{C}`, and the order on the four property sets is the Boolean lattice on two atoms.
  The partial file said the paper had no such monoid; that was wrong.
* **[mine]** That corner is a band: `x ⊕ x = x` for whole vectors. The crate's fourth corner
  identifies only an item with its immediate repeat. They are different corners with the
  same property set.
* Theorem 1 (section 2.2): a well-formed homomorphism preserves the properties of the target
  monoid. There is no theorem that the typing rule is sound for well-definedness.
* Section 10: checking such laws for arbitrary operators is hard for a compiler; this
  calculus is a subset where the inconsistency is always detected at compile time.

### 1.2 The mechanizations: how each enforces the fold rule

| system | a bag is | a set is | how a fold is forced to respect the laws | converse proved? |
|---|---|---|---|---|
| Cubical Agda | HIT `FMSet`: `[]`, `_∷_`, path `comm`, `trunc` | HIT `LFSet`: the same plus path `dup` | the recursor has the law as an argument; no recursor without it | no |
| Choudhury–Fiore | HIT `MSet` with path `swap` | — | the same; and the universal property as an equivalence | the universal property is two-sided, for monoid maps |
| Frumin et al. (Coq, HoTT library) | — | `FSet` (Kuratowski: `∅`, `{a}`, `∪` with five laws) and `FSetC` (listed) | the recursor takes the five laws | no |
| mathlib | `Quotient` of `List` by `Perm` | `Finset`: a multiset with a `Nodup` proof | `Quot.liftOn` needs a proof of respect; the fold takes it as a type class | no |
| math-comp `bigop` | none: a plain `seq` | none | each re-indexing lemma asks for the structure it needs | no |
| stdpp | `gmultiset` | `gset` and any `FinSet` | none at the definition: `set_fold` is `foldr` over `elements`; laws are hypotheses of the lemmas | no |
| Hydro Lean | `Multiset` | `RetryPool` = `Multiset` modulo equal support | `Quotient.lift`; the obligation is a `Prop` indexed by the two markers | no |
| crate `Square.agda` | `List` with the relation `Same once any` | `List` with `Same again any` | a theorem, `Laws.exact`, in both directions | **yes** |

**Cubical Agda** [read].

```agda
data FMSet (A : Type ℓ) : Type ℓ where
  []    : FMSet A
  _∷_   : (x : A) → (xs : FMSet A) → FMSet A
  comm  : ∀ x y xs → x ∷ y ∷ xs ≡ y ∷ x ∷ xs
  trunc : isSet (FMSet A)

module Rec {ℓ'} {B : Type ℓ'} (BType : isSet B)
  ([]* : B) (_∷*_ : A → B → B)
  (comm* : (x y : A) (b : B) → x ∷* (y ∷* b) ≡ y ∷* (x ∷* b)) where
  f : FMSet A → B

data LFSet (A : Type ℓ) : Type ℓ where
  []    : LFSet A
  _∷_   : (x : A) → (xs : LFSet A) → LFSet A
  dup   : ∀ x xs   → x ∷ x ∷ xs ≡ x ∷ xs
  comm  : ∀ x y xs → x ∷ y ∷ xs ≡ y ∷ x ∷ xs
  trunc : isSet (LFSet A)

module Rec {ℓ} {B : Type ℓ} ([]* : B) (_∷*_ : (x : A) → B → B)
  (comm* : (x y : A) (xs : B) → (x ∷* (y ∷* xs)) ≡ (y ∷* (x ∷* xs)))
  (dup* : (x : A) (b : B) → (x ∷* (x ∷* b)) ≡ (x ∷* b))
  (trunc* : isSet B) where
  f : LFSet A → B
```

* `comm*` and `dup*` are `Square.Laws.Commutes` and `Square.Laws.Idempotent` with the
  arguments flipped. `comm` and `dup` are `Square.Same`'s constructors `swap` and `retry`.
* `FiniteMultiset/Properties.agda`: `comm-++`; module `FMSetUniversal` with `f-extend`,
  `f-extend-++`, `f-extend-unique : h ≡ f-extend` (a map into a commutative monoid extends
  uniquely).
* `ListedFiniteSet/Properties.agda`: `comm-++`, `idem-++ : xs ++ xs ≡ xs`. No universal
  property for the free semilattice.
* `FiniteMultiset/CountExtensionality.agda` (189 lines; the partial file missed it): for a
  discrete `A`, two multisets with equal counts for every element are equal (`Thm`).
* No Kuratowski-finite-set module in the library (grep: no match).
* Status: Cubical Agda; no `postulate` in the seven files. Univalence and HITs are native,
  so nothing is assumed; but the files are not `--safe --without-K` in the crate's sense.

**Choudhury and Fiore, "Free Commutative Monoids in Homotopy Type Theory"** [read].
* Constructions: the universal-algebraic HIT `ACM` (Def. 2.12, Thm. 2.13), the swapped list
  `sList` (Def. 2.14, Thm. 2.20), a quotient of lists (Thm. 6.13), the commuted list `cList`
  (Def. 6.15, Thm. 6.17). Each is proved to be the free commutative monoid.
* Section 6.1 characterises equality of multisets by a commutation relation (Thm. 6.3,
  Thm. 6.8), without decidable equality on the carrier.
* In the artifact:

```agda
univ : ∀ {ℓ₁} {ℓ₂} (A : Type ℓ₁) {M : Type ℓ₂} (CM : CMon M) → CMonHom (MSetCMon A) CM ≃ (A → M)
```

* Section 7.2 states the relation to finite sets: their `ACM` is Frumin et al.'s `K(A)`
  without the idempotence axiom, and `sList` is the listed finite set without the
  duplication axiom.
* Status: `set/MSet.agda`, `MSet/Universal.agda`, `CMon.agda` are `--cubical --safe`.
  `set/QSet.agda` and `set/Perm.agda` have `postulate`s (symmetry, transitivity and
  congruence of the permutation relation; the two directions between the relations);
  `Esp.agda` uses `--allow-unsolved-metas`. The paper says the formalisation is partial,
  about 3,000 lines (section 7.6, Table F.1).
* "Symmetries in free commutative monoids", named in the brief: I found no paper of that
  title (arXiv title search: no result). The nearest things are section 7.5 of this paper
  (free symmetric monoidal groupoids as the next step) and the artifact's `gpd/` directory,
  whose HITs are `postulate`d under `--rewriting`. Not read further.

**Frumin, Geuvers, Gondelman, van der Weide, "Finite Sets in HoTT"** [read: artifact only].
`FSet A` has constructors `E`, `L`, `U` and axioms `assoc`, `comm`, `nl`, `nr`,
`idem : {|x|} ∪ {|x|} = {|x|}`, `trunc`. Idempotence is stated for singletons only; for all
sets it is derived. `repr_iso : FSet A <~> FSetC A` relates it to the listed form. HITs are
`Private Inductive` with `Axiom` path constructors (the HoTT library's device); one
`Admitted` in `misc/empty_set.v`.

**mathlib** [read].

```lean
def Multiset.{u} (α : Type u) : Type u := Quotient (List.isSetoid α)

def foldr (f : α → β → β) [LeftCommutative f] (b : β) (s : Multiset α) : β :=
  Quot.liftOn s (fun l => List.foldr f b l) fun _l₁ _l₂ p => p.foldr_eq b

theorem Perm.foldr_eq {f : α → β → β} {l₁ l₂ : List α} [lcomm : LeftCommutative f] (p : l₁ ~ l₂) :
    ∀ b, foldr f b l₁ = foldr f b l₂

variable (op : α → α → α) [hc : Std.Commutative op] [ha : Std.Associative op]
def fold : α → Multiset α → α := foldr op                       -- Multiset.fold

def fold (b : β) (f : α → β) (s : Finset α) : β := ...          -- Finset.fold, same two instances
theorem fold_insert [DecidableEq α] (h : a ∉ s) : ...
theorem fold_insert_idem [DecidableEq α] [hi : Std.IdempotentOp op] : ...
theorem fold_image_idem [DecidableEq α] {g : γ → α} {s : Finset γ} [hi : Std.IdempotentOp op] : ...
theorem fold_dedup_idem [DecidableEq α] [hi : Std.IdempotentOp op] (s : Multiset α) (b : α) :
    (dedup s).fold op b = s.fold op b

def noncommFoldr (s : Multiset α)
    (comm : { x | x ∈ s }.Pairwise fun x y => ∀ b, f x (f y b) = f y (f x b)) (b : β) : β
```

* A bag fold needs a commutative step because `Quot.liftOn` will not take the list fold
  without `Perm.foldr_eq`, and that lemma needs `LeftCommutative`.
* **`Finset.fold` does not need idempotence.** It asks `Std.Commutative` and
  `Std.Associative` only. A `Finset` is a multiset already free of duplicates, so each member
  is folded once. Mathlib's set is a normal form, not a quotient by "repeats mean nothing".
* Idempotence appears exactly where two representations differ by repeats: `fold_dedup_idem`,
  `fold_insert_idem` (no `a ∉ s`), `fold_image_idem` (no injectivity). `Finset.sup` is a fold
  of `⊔`, stated for `SemilatticeSup` with `OrderBot`, and its insert and image lemmas are
  those.
* `noncommFoldr` asks commutation only between the members present.
* Status: the definitions compute. Mathlib at large uses `propext`, `Quot.sound`,
  `Classical.choice`.

**math-comp `bigop.v`** [read]. `\big[op/idx]_(i <- r | P i) F i` is a fold over a plain
sequence. The levels are lemmas:

```coq
(* Section SemiGroupProperties / Abelian:  Variable op : SemiGroup.com_law R. *)
Lemma perm_big (I : eqType) r1 r2 (P : pred I) F :
    perm_eq r1 r2 ->
  \big[op/x]_(i <- r1 | P i) F i = \big[op/x]_(i <- r2 | P i) F i.

(* Section MonoidProperties / Abelian:  Variable op : Monoid.com_law 1. *)
Lemma eq_big_idem (I : eqType) (r1 r2 : seq I) (P : pred I) F :
    idempotent_op *%M -> r1 =i r2 ->
  \big[*%M/1]_(i <- r1 | P i) F i = \big[*%M/1]_(i <- r2 | P i) F i.
```

* List: any monoid law, equal sequences (`big_cat` is in the `Plain` section). Bag:
  `com_law` and `perm_eq`. Set: `com_law`, `idempotent_op`, same members (`=i`).
* This is the hierarchy as "which relation on index sequences a fold is blind to": the form
  `Square.agda` uses. `eq_big_idem`'s proof is `Square.set-corner`'s: remove repeats on both
  sides (`big_undup`), then permute.
* Sufficient direction only. No `Axiom`, no `Admitted` in the file.

**stdpp** [read].

```coq
Definition set_fold `{Elements A C} {B} (f : A → B → B) (b : B) : C → B := foldr f b ∘ elements.

Lemma set_fold_proper {B} (R : relation B) `{!PreOrder R}
    (f : A → B → B) (b : B) `{!∀ a, Proper (R ==> R) (f a)}
    (Hf : ∀ a1 a2 b, R (f a1 (f a2 b)) (f a2 (f a1 b))) :
  Proper ((≡) ==> R) (set_fold f b : C → B).

Lemma set_fold_union (f : A → A → A) (b : A) X Y :
  IdemP (=) f → Comm (=) f → Assoc (=) f →
  set_fold f b (X ∪ Y) = set_fold f (set_fold f b X) Y.

Lemma set_fold_disj_union (f : A → A → A) (b : A) X Y :
  Comm (=) f → Assoc (=) f → X ## Y →
  set_fold f b (X ∪ Y) = set_fold f (set_fold f b X) Y.
```

* The fold exists for every `f`. It is the fold over whichever list `elements` returns. The
  laws are needed to prove it is a function of the set (`set_fold_proper`) or to split a
  union.
* The same split as in mathlib: a disjoint union needs commutativity; an overlapping union
  needs idempotence too. `set_fold_union_strong` asks idempotence only for members of
  `X ∩ Y` and commutation only between distinct members of `X ∪ Y`.
* The laws are stated up to a preorder `R`, not equality. Its comment says idempotence has
  to be written in one direction because `R` is not symmetric. This is a refinement reading
  of the fold rule that no other system here has.
* `gmultiset`: `gmultiset_set_fold_disj_union` asks `Comm` and `Assoc`.
* Status: Coq, axiom-free library **[recall]**.

**Datafun** (Arntzenius and Krishnaswami, ICFP 2016) [read: two passages of the source].
The only eliminator of a set is `⋁(x ∈ e₁) e₂` at a *semilattice type* `L` (rule `⋁`). So
"a fold over a set needs a commutative idempotent operation" is enforced by the grammar of
types: only semilattice types can be the result. The paper's main concern is monotonicity,
tracked by a second function type.

### 1.3 Hydro: the two clauses as Rust types, checked at the fold, with a Lean model

The first survey missed this. It is the closest existing system [read].

Dates from `git log`: order markers were in the code by 2024-12; `Retries` was added
2025-07-11 (#1910); the fold was made to ask for proofs 2026-01-08 (101c7c70); the Lean
model `hydro_lean` was added 2026-11-11 (7d917d6d, #3190), nine days before this survey.

**The Rust types** (`stream/mod.rs`, `boundedness.rs`):

```rust,ignore
pub struct Stream<Type, Loc, Bound: Boundedness = Unbounded,
                  Order: Ordering = TotalOrder, Retry: Retries = ExactlyOnce> { .. }

pub enum TotalOrder {}   pub enum NoOrder {}
pub enum ExactlyOnce {}  pub enum AtLeastOnce {}
pub enum Bounded {}      pub enum Unbounded {}

pub trait MinOrder<Other: ?Sized> { type Min: Ordering; }
impl<O: Ordering> MinOrder<O> for TotalOrder { type Min = O; }
impl<O: Ordering> MinOrder<O> for NoOrder    { type Min = NoOrder; }
pub trait WeakerOrderingThan<Other: ?Sized>: Ordering {}
impl<O, O2: Ordering> WeakerOrderingThan<O2> for O where O: Ordering + MinOrder<O2, Min = O> {}
// the same for Retries: MinRetries, WeakerRetryThan
pub trait IsOrdered: Ordering {}        impl IsOrdered for TotalOrder {}
pub trait IsExactlyOnce: Retries {}     impl IsExactlyOnce for ExactlyOnce {}
pub trait IsBounded: Boundedness {}     impl IsBounded for Bounded {}
```

* Every trait is `#[sealed]`. The `Is*` traits carry `#[diagnostic::on_unimplemented]`
  messages.
* `weaken_ordering<O2: WeakerOrderingThan<O>>` and `weaken_retries` go to a weaker contract.
  `assume_ordering` and `assume_retries` go to a stronger one and take a `nondet!` token (the
  counterpart of the crate's `declare(.., "reason")`).
* `KeyedStream<K, V, Loc, Bound, Order, Retry>`: order and retries are stated within each
  group.
* `Boundedness::PreserveOrderIfBounded<InO>` is `InO` for `Bounded` and `NoOrder` for
  `Unbounded`: a join keeps the left order only if the right side is bounded.

**The check at the fold** (`properties/mod.rs`):

```rust,ignore
pub fn fold<A, I, F, C, Idemp, M, B2: SingletonBound>(self, init: .., comb: ..) -> Singleton<A, L, B2>
where C: ValidCommutativityFor<O>, Idemp: ValidIdempotenceFor<R>, B: ApplyMonotoneStream<M, B2>, ..

pub trait ValidCommutativityFor<O: Ordering> {}
impl ValidCommutativityFor<TotalOrder> for NotProved {}
impl<O: Ordering> ValidCommutativityFor<O> for Proved {}

pub trait ValidIdempotenceFor<R: Retries> {}
impl ValidIdempotenceFor<ExactlyOnce> for NotProved {}
impl<R: Retries> ValidIdempotenceFor<R> for Proved {}
```

* A fold over a `NoOrder` stream compiles only with a commutativity proof attached to the
  closure; over `AtLeastOnce`, only with an idempotence proof.
* A proof is a `ManualProof` (a written reason) or a `VerusCommutativeProof` /
  `VerusIdempotentProof`. For the latter a macro generates the obligation from the closure
  body: run an element once and twice in a row from equal states and require equal
  observable results. Verus checks it.
* The doc comment of `VerusIdempotentProof` says that with a commutativity proof the
  obligation also covers duplicates that are not adjacent. That is `Square.absorb`.
* It also says the simulator does not inject retries, so idempotence claims are not explored
  by simulation at all.
* The fold does not ask for `Bounded`: on an unbounded stream it returns a live singleton
  (`ApplyMonotoneStream`).

**The Lean model** (`hydro_lean/Hydro/Grades.lean`, read in full; mathlib `Multiset`):

```lean
def stutterSetoid (α : Type _) [DecidableEq α] : Setoid (List α) where
  r a b := destutter a = destutter b
def StutterSeq (α : Type _) [DecidableEq α] : Type _ := Quotient (stutterSetoid α)

def supportSetoid (α : Type _) : Setoid (Multiset α) where
  r a b := ∀ x, x ∈ a ↔ x ∈ b
def RetryPool (α : Type _) : Type _ := Quotient (supportSetoid α)

@[reducible] def PoolCarrier (α : Type _) [DecidableEq α] : StrOrd → Retries → Type _
  | .totalOrder, .exactlyOnce => List α
  | .totalOrder, .atLeastOnce => StutterSeq α
  | .noOrder, .exactlyOnce => Multiset α
  | .noOrder, .atLeastOnce => RetryPool α

@[reducible] def FoldOkP {α σ : Type _} :
    StrOrd → Retries → (Pre : α → α → Prop) → (σ → α → σ) → Prop
  | .totalOrder, .exactlyOnce => fun _ _ => True
  | .noOrder, .exactlyOnce => fun Pre g => ∀ s x y, Pre x y → g (g s x) y = g (g s y) x
  | .totalOrder, .atLeastOnce => fun _ g => ∀ s x, g (g s x) x = g s x
  | .noOrder, .atLeastOnce => fun Pre g =>
      (∀ s x y, Pre x y → g (g s x) y = g (g s y) x) ∧ (∀ s x, g (g s x) x = g s x)

def PoolFold {α σ : Type _} [DecidableEq α] :
    (ord : StrOrd) → (ret : Retries) → (Pre : α → α → Prop) → [DecidableRel Pre] →
    (g : σ → α → σ) → (init : σ) →
    (ok : @FoldOkP α σ ord ret Pre g) → PoolCarrier α ord ret → σ

def PoolLe ... -- prefix / prefix of destuttered lists / sub-multiset / support inclusion
```

* The file's header table has the crate's four corners, one row each: carrier, which
  executions are identified, and the consumer's obligation.
* The fourth corner is sequences modulo consecutive repeats. `destutter` is the crate's
  `squash`; `StutterSeq.foldl_destutter` is `Square.Laws.sound` at `(again, fixed)`;
  `FoldOkP .totalOrder .atLeastOnce` is `Square.Laws.Idempotent` verbatim.
* `RetryPool.foldl_dedup_of` is `Square.absorb` applied to a fold.
* Commutativity is conditional on a pairwise fact `Pre` about the members (the idea of
  mathlib's `noncommFoldr`), because real closures commute only on pairs that can occur. On
  content that violates `Pre` the fold returns its seed. The crate has no counterpart.
* `PoolLe` is a growth order per corner; `destutter_append_prefix` shows that appending
  arrivals grows the class. `StutterSeq.head?` shows the first item is well defined at the
  fourth corner.
* Not in the file: the converse (a fold blind to the corner's relation keeps the laws); the
  corner relations presented by generators and then characterised (the setoids are the
  characterisations, by definition); a statement that the four corners form an order with
  weakening maps; boundedness; an exit clause.
* Status (README): no `sorry`; rests on `propext`, `Classical.choice`, `Quot.sound`.
  Classical. `DecidableEq α` is assumed for the two retry corners.

### 1.4 Other typed stream contracts

**Mamouras, Stanford, Alur, Ives, Tannen, "Data-Trace Types for Distributed Stream
Processing Systems" (PLDI 2019)** [read-f]. The first survey and the partial file both
missed it. It is the closest prior treatment of the crate's *order* clause, `Per` included.
* A data-trace type is a pair `(A, D)`: a tagged alphabet and a dependence relation on
  tags. A trace is a class of sequences under swapping adjacent items whose tags are
  independent (Mazurkiewicz traces).
* One tag depending on itself gives sequences; `D = ∅` gives bags; `D = {(k, k)}` gives
  streams ordered within a key and not across keys.
* Definition 3.5: a sequence function is consistent when equivalent inputs give equivalent
  cumulative outputs. Definition 3.6: a transduction is monotone for the prefix order.
* Operator templates carry the obligations (the keyed-unordered one needs an associative,
  commutative combine; the keyed-ordered one must keep keys). Theorem 4.2: every computation
  built from the templates is consistent. Corollary 4.4: any parallel deployment is
  equivalent to the graph.
* Not there: duplicates or idempotence; finiteness; subtyping or any order between trace
  types; the converse; a mechanization. Feedback cycles are excluded.
* **[mine]** `Square.Keyed.SameK` is the data-trace type with `D = {(k, k)}`, and
  `Square.Keyed.keyed-sound` is Theorem 4.2 for one fold. `Square.Keyed.keyed-complete` (the
  converse) is not in the paper.

**Flo** (Laddad, Cheung, Hellerstein, Milano; arXiv 2411.08274) [read]. The paper behind
Hydro's boundedness marker.
* A stream type is a collection type with a flag `B` or `U`. Figure 2 has one subtyping
  rule: `(C, B) ≤ (C, U)`, bounded may be used where unbounded is expected.
* `fixed(c) ≜ ∀c′. c ++ c′ = c`: a collection that takes no more data.
* Definition 3.1 (eager execution): stepping on part of the input and then adding the rest
  reaches the same stuck state as stepping with all of it. Definition 3.3 (streaming
  progress): with the bounded inputs fixed, the outputs are maximal and the bounded outputs
  are fixed.
* Lemma 4.3: every graph is deterministic and satisfies eager execution. Paper proofs.
* The collection language is abstract; section 3.2 says the concatenation need not be
  commutative or associative. So Flo does not order collection types by their laws.

**Stream Types** (Cutler et al., PLDI 2024; arXiv
2307.09553) [read]. Types `s · t` (in sequence), `s ‖ t` (in parallel), sums, star.
Theorem 3.2 (homomorphism): running on a prefix and then on the rest equals running on the
whole. Theorem 3.3 (determinism): feeding two parallel contexts in either order gives equal
terms and outputs. Line 1136 places sequences and bags at the two ends of a pomset
spectrum. No retries, no finite/infinite clause. Not mechanized.

### 1.5 Merge laws and convergence

* **Shapiro, Preguiça, Baquero, Zawirski** [read: section 2.3]. A least upper bound is
  commutative, idempotent and associative (after Def. 2.4). Proposition 2.1: replicas of a
  state-based CRDT converge. The text states the channel consequence: because merge is
  idempotent and commutative, messages may be lost, reordered, or delivered several times.
  Proposition 2.2: an op-based CRDT converges if concurrent operations commute, under
  reliable delivery in delivery order. Sufficient direction only.
* **Li and Lee, "A Preliminary Model of Coordination-free Consistency"** [read].

  ```
  Definition 3.2 (SEC).  ∀c₁, c₂ ∈ C.  I(c₁) = I(c₂) ⇒ E(c₁) = E(c₂)
  Theorem 3.3 (necessary).  SEC implies  (1) E(c W i) = E(c M (s₀ W i)),
      (2) M associative, (3) M commutative, (4) M idempotent.
  Theorem 3.4 (sufficient).  (1)–(4) imply SEC.
  Corollary 3.5.  SEC ⇔ (1) and M is associative, commutative, idempotent.
  ```

  `I(c)` is the *set* of inputs a clause uses, so SEC is "blind to everything but the set":
  the crate's `Blind again any`. This is the only source besides the crate with both
  directions, and its necessity proof has the crate's shape: each law is one instance of
  SEC. It is about a merge of states; the crate's is about a step eating an item.
  Definition 5.7 (consistent under partition): `c₀ ⪯ c ⇒ Q(E(c₀)) ≤ Q(E(c))`, a query on a
  part is below the query on the whole. Corollary 6.5 is CALM, both directions. Paper
  proofs.
* **Gomes, Kleppmann, Mulligan, Beresford** [read: 4.2–4.4]. Isabelle/HOL.

  ```
  theorem convergence:
    assumes set xs = set ys and concurrent-ops-commute xs and concurrent-ops-commute ys
      and distinct xs and distinct ys and hb-consistent xs and hb-consistent ys
    shows apply-operations xs = apply-operations ys
  ```

  Commutation is asked only of concurrent operations, and the lists must respect
  happens-before: a partial-commutation (trace) statement, mechanized. `distinct` rules out
  repeats, so it is the bag level with a dependence relation, not the set level.
* **"Keeping CALM"** [read: by search]. States CALM (Theorem 1) and defines confluence as
  the same outputs for any ordering and batching. It cites Ameloot et al. for the proof.
* **LVars**: section 4. **Bloom^L**: not read; I remember lattice types with monotone
  functions and morphisms between them **[recall]**.

### 1.6 Correspondence to `execution.rs`

| crate piece | their object | relation | precise statement |
|---|---|---|---|
| three corners of idempotence × order | Boom hierarchy (Meertens §5; Ringads §2.3) | **same** | laws of the join: associative / and commutative / and idempotent |
| the fold rule | Meertens §5; Ringads §3.1; Fegaras–Maier Def. 2 | **same**, 1986 | the reducing operator must satisfy the laws the structure's join does |
| `Satisfies` on those two clauses | Fegaras–Maier `⊗ ⪯ ⊕ ≡ ψ(⊗) ⊆ ψ(⊕)`, rule (T15) | **same order** on property sets, checked at compile time | a fold is typed only if the target has the source's properties |
| the fourth corner (a repeat right after the item, order kept) | Hydro Lean `StutterSeq` | **same** | sequences modulo `destutter`; obligation `∀ s x, g (g s x) x = g s x` |
| the fourth corner | Fegaras–Maier vector monoid, `ψ = {I}`; Bunkenburg code `1101` [mine] | **different corner, same property set** | theirs is a band (blocks are idempotent); `Square.not-a-band` separates the two |
| `Provides`/`Needs` as sealed phantom types with diagnostics | Hydro `Ordering`, `Retries`, `Boundedness`, `IsOrdered`, `ValidCommutativityFor<O>` | **same mechanism** | marker enums, sealed traits, a `Min` type function, a bound at each consumer |
| `And`, `GivenMeet` | Hydro `MinOrder`, `MinRetries` | **same** | the weaker of two givens, computed in types |
| `declare(.., "reason")` | Hydro `assume_ordering(nondet!(..))`, `manual_proof!` | **same device** | an unchecked claim with a written reason |
| `Square.Laws.sound` | Cubical `Rec`; mathlib `Perm.foldr_eq`; math-comp `perm_big`, `eq_big_idem`; stdpp `set_fold_proper`; Hydro Lean `PoolFold` | **same theorem**, five encodings | laws of the step ⇒ the fold is blind to the corner's relation |
| `Square.Laws.complete` (blind ⇒ laws) | Li–Lee Thm. 3.3 | **analogy** | the one converse found; about a merge, not a step; paper proof |
| `Square.Same` (`swap`, `retry`) | Cubical `LFSet` paths `comm`, `dup` | **same generators** | the crate's relation is the setoid presentation of the HIT |
| `Square.set-exact`, `Square.stutter-exact` | Hydro Lean's two setoids; Choudhury–Fiore Thm. 6.8 for bags | **special case / analogy** | Hydro takes the characterisation as the definition; the crate derives it from generators |
| `Square.absorb` | Hydro `foldl_dedup_of`, and the `VerusIdempotentProof` doc comment | **same** | with no order, a repeat in place is a repeat anywhere |
| `Per<Across, Within>`, `Square.Keyed` | data-trace types `(A, D)` with `D = {(k,k)}`; Hydro `KeyedStream`; Gomes's `hb-consistent` | **same** (one level) | Mazurkiewicz traces; a step must commute on independent letters |
| `Per` nested, `AfterRekey`, `Keyed.rekey-demotes` | — | not found | — |
| finiteness: subsets of {halts, stalls, endless} | Flo and Hydro `B ≤ U` | **special case**: two points of seven | `Bounded` ≈ {halts}; `Unbounded` ≈ no promise; no `stalls` atom, no "never ends" as a need |
| "a fold reads to the end, so it refuses endless" | Flo: `fold` withholds output until the input is fixed; Hydro `IsBounded` on `first`, `collect_vec`, etc. | **same idea** | a bound at the consumer |
| `filter` of an endless stream may stall | Paulin-Mohring: `filter`'s output is finite or infinite, undecidably, which is why streams carry a silent step | **analogy** [mine] | "stalls" is `Eps` for ever |
| adapter relations, `Image`, `Preimage`, `Lattice.galois` | Hydro `PreserveOrderIfBounded` is one such table entry | **not found** as a relation with adjoints | — |
| exit clause (`CanExitEarly`, `MustFinish`, `SoFar`) | Flo eager execution; Li–Lee Def. 5.7; CALM monotonicity; data-trace Def. 3.6; Hydro Lean `PoolLe` | **analogy** | each says the answer on a part is consistent with the answer on the whole; none is a clause compared between a producer and a consumer |
| "stronger never hurts", clause by clause | Fegaras–Maier `⪯`; Flo's `≤`; Hydro `Weaker*Than` | **same**, per clause | no source has the four-clause product |

### 1.7 Was the first survey right that the contract lattice is "not found"?

No for the first two clauses; partly for the third; yes, as far as I read, for the fourth
and for the product of four.

* **Idempotence × order, as an order with a compile-time provides/needs check: found three
  times.** Fegaras and Maier (2000): property sets, the order, a typing rule, and all four
  property sets inhabited. Data-trace types (2019): the order clause with per-key order, as
  types checked on operator templates. Hydro (2024–2026): both clauses in Rust's type system
  with the same sealed-marker technique, and a Lean model of all four corners, the stutter
  corner included.
* **The rule is 40 years old** (Meertens 1986), with the examples the crate's documentation
  uses.
* **Mechanized statements of the sufficiency theorem: found in six systems.**
* **Finiteness: found as a two-point clause** (Flo, Hydro). Three atoms with `stalls`, the
  powerset order, "never ends" as a need, and adapters as relations: not found.
* **Exit: not found as a contract clause.**
* **The converse (`Square.Laws.complete`): not found mechanized.** Li–Lee have it on paper
  for merges.

---

## 2. In-order delivery and reorder buffers

### 2.1 Verdi's sequence-number transformer

`theories/Systems/SeqNum.v`, `SeqNumCorrect.v` [read]. Coq. Imports
`FunctionalExtensionality` and uses it four times (lines 530, 578, 610, 616), to equate
filter predicates and state functions. No `Admitted`, no `Axiom`.

**What it is.** A transformer of systems: it wraps the data and messages of any
`MultiParams` instance.

```coq
Record seq_num_data := mkseq_num_data { tdNum : nat; tdSeen : list (name * list nat); tdData : data }.
Record seq_num_msg  := mkseq_num_msg  { tmNum : nat; tmMsg : msg }.

Fixpoint processPackets (seq_num : nat) (packets : list (name * msg)) : nat * list (name * seq_num_msg) :=
  match packets with
    | [] => (seq_num, [])
    | p :: ps => let (n', pkts) := processPackets seq_num ps in
                 (S n', (fst p, mkseq_num_msg n' (snd p)) :: pkts)
  end.

Definition seq_num_net_handlers (dst src : name) (m : seq_num_msg) (state : seq_num_data) :=
  let seen_src := assoc_default name_eq_dec (tdSeen state) src [] in
  if member (tmNum m) seen_src then ([], state, [])
  else let '(out, data', pkts) := net_handlers dst src (tmMsg m) (tdData state) in
       let (n', tpkts) := processPackets (tdNum state) pkts in
       (out, mkseq_num_data n' (assoc_set name_eq_dec (tdSeen state) src (tmNum m :: seen_src)) data', tpkts).
```

* A sender numbers its outgoing messages from one counter. `processPackets` numbers a batch
  from its tail, so within a batch the numbers run against list order: here a number is a
  unique tag, not a position.
* A receiver keeps, per sender, the list of every number seen, and drops a message whose
  number is in it. The list is never trimmed.
* It does **not** reorder. A message is handled when it arrives.

**The refinement map.**

```coq
Definition revertNetwork (net : seq_num_network) : orig_network :=
  mkNetwork
    (map revertPacket
         (filter (fun p => if member (tmNum (pBody p))
                                     (assoc_default name_eq_dec (tdSeen (nwState net (pDst p))) (pSrc p) [])
                           then false else true)
                 (dedup pkt_eq_dec (nwPackets net))))
    (fun h => tdData (nwState net h)).
```

The abstract network holds one copy of each packet whose number its destination has not
seen, numbers stripped. Abstract node state is `tdData`.

**The invariants**, each proved inductive over `step_dup`:

```coq
Definition sequence_sane (net : seq_num_network) :=
  forall p, In p (nwPackets net) -> tmNum (pBody p) < tdNum (nwState net (pSrc p)).

Definition sequence_seen (net : seq_num_network) :=
  forall h h' n, In n (assoc_default name_eq_dec (tdSeen (nwState net h')) h []) -> n < tdNum (nwState net h).

Definition sequence_equality (net : seq_num_network) :=
  forall p p', In p (nwPackets net) -> In p' (nwPackets net) ->
    tmNum (pBody p) = tmNum (pBody p') -> pSrc p = pSrc p' -> p = p'.
```

Every number in flight is below its sender's counter; every number seen is below its
sender's counter; a number and a sender determine the packet.

**The theorems.**

```coq
Lemma reachable_revert_step :
  forall st st' tr, reachable step_dup step_async_init st -> step_dup st st' tr ->
    step_async (revertNetwork st) (revertNetwork st') tr \/
    (revertNetwork st = revertNetwork st' /\ filterMap trace_non_empty_out tr = []).

Lemma step_dup_star_revert_simulation :
  forall net tr, step_dup_star step_async_init net tr ->
    exists tr', step_async_star step_async_init (revertNetwork net) tr' /\
                filterMap trace_non_empty_out tr = filterMap trace_non_empty_out tr'.

Theorem true_in_reachable_transform :
  forall P, true_in_reachable step_async step_async_init P ->
            true_in_reachable step_dup step_async_init (fun net => P (revertNetwork net)).
```

* `step_dup` (`Core/Net.v` 370–387): deliver any packet in the bag, take an input, or
  duplicate a packet. `step_async` is the same without duplication. Both reorder.
* Shape: a stuttering forward simulation through a function. One concrete step is one
  abstract step with the same trace, or no abstract step and no visible output (a dropped
  duplicate, or the duplication itself).
* Consequence: every invariant of the original system on a non-duplicating network holds,
  through `revertNetwork`, on the duplicating one. Safety only.

### 2.2 IronFleet's single-delivery layer

`ironfleet/src/Dafny/Distributed/Protocol/SHT/SingleDelivery.i.dfy`, `InvDefs.i.dfy`
[read]. Dafny (SMT; classical). Not in the partial file. Nearer to the adapter than Verdi,
because it orders.

```dafny
type TombstoneTable = map<NodeIdentity,nat_t>     // highest sequence number received from each node
datatype AckState<MT> = AckState(numPacketsAcked:nat, unAcked:seq<SingleMessage<MT>>)

predicate NewSingleMessage(s:SingleDeliveryAcct, pkt:Packet)
{   pkt.msg.SingleMessage? &&
    var last_seqno := TombstoneTableLookup(pkt.src, s.receiveState);
    pkt.msg.seqno == last_seqno + 1 }
```

* The receiver keeps one number per sender and accepts only the next one. An early packet is
  not buffered; it is ignored and comes again by retransmission. A late or repeated one is
  acknowledged again and ignored. So delivery is exactly once and in order with a receive
  window of one.
* The sender keeps the unacknowledged messages and a count of acknowledged ones; an
  acknowledgement is cumulative (`TruncateUnAckList`).
* Invariants (`InvDefs.i.dfy`):

```dafny
predicate UnAckedListsSequential(acct)          // unAcked[i].seqno + 1 == unAcked[i+1].seqno
predicate UnAckedListExceedsNumPacketsAcked(acct)  // unAcked[0].seqno == numPacketsAcked + 1
predicate UnAckedListInNetwork(s)               // every unacknowledged message is a packet in the network
predicate PacketInFlight(s, pkt)                // in the network and seqno > the receiver's tombstone
```

* The abstraction function for the hash table built on it (`FindHashTable`) reads a key's
  data from the in-flight packet that claims it, else from the host that claims it. Again a
  non-flushing map: state ↦ what it stands for.
* I did not read the proof files (3,856 lines).

### 2.3 Hosabettu, Srivas, Gopalakrishnan: completion functions (CAV 1999)

[read-f]. PVS.

* **Model.** A reorder buffer between `rb_end` (oldest) and `rb_front` (first free);
  instruction states issued, dispatched, executed, written back; unbounded buffer; no
  memory, branches or exceptions; one issue and one retire per cycle.
* **Completion function.** `Complete_instr`, by state: the effect on the register file of
  finishing that instruction.
* **Abstraction.** `Complete_till(q, rbi)` completes entries from the oldest up to `rbi`;
  `ABS(q) = projection(Complete_till(q, rb_front(q) - 1))`: flush everything, then project.
* **Criterion.** One implementation step commutes with zero or one specification steps,
  chosen by a synchronization function; plus no endless stutter, eventual flush, and
  invariants closed under the step.
* **Main verification condition** (`same_rf`), by induction on `rbi`, eight cases:

  `valid_rb_entry?(q,rbi) ⇒ rf(Complete_till(q,rbi)) = rf(Complete_till(I_step(q,s,i),rbi))`

* **Invariants.** Instruction states exhaustive and exclusive; per-state facts; a feedback
  invariant (a ready operand equals the register file after completing the earlier entries).
* **Liveness**: a sketch under fairness of the scheduler. Effort: 12 person-days after a
  week of planning.

### 2.4 Lee and Kang (arXiv 2607.18727v2, 2026)

[read]. Rocq, on the Fjfj framework; proofs largely written by language-model agents.

* Theorem 1: `∀n. n · CoreImpl + DMem + IMem ⊑ RISC-V_prom`.
* Refinement (section 2.3): a simulation relation between states such that related states
  are indistinguishable through methods and every method preserves the relation "in lock
  step". Transitive and compositional. Line 370: it guarantees safety only; eventual
  retirement is left out.
* The proof goes through `CoreInO`, a one-instruction-at-a-time core. For
  `CoreOoO ⊑ CoreInO` (section 3.4) retirement is in program order although computation is
  not; earlier computation steps are matched while the specification stalls. Two invariants:
  each computed operand agrees with the last earlier writer still in flight, else with the
  register file; each completed load's value has one of three origins.
* The reorder buffer (section 4.2) is specified as a sorted indexed list: enqueue at the
  tail, dequeue only the head, and only an executed head with an empty speculation mask.
  Section 4.5: each buffer entry corresponds one-to-one to an in-flight instruction of the
  specification.
* The partial file's "about 64,000 lines" and "the specification takes zero or more steps"
  are not in the text I read; removed.

### 2.5 Sliding window

**Badban, Fokkink, Groote, Pang, van de Pol (FAC 2005)** [read-f]. Window `n`, numbers
modulo `2n`; media lose and do **not** reorder (the paper says reordering would break the
protocol). Theorem 5.1: the protocol with internal actions hidden is branching bisimilar to
a FIFO queue of capacity `2n`. Method: cones and foci, with a state mapping `φ` that reads a
list off the state: the receiver's buffer up to its first empty cell, then the sender's
buffer from there. Lemma 7.9 lists 25 invariants (pointer bounds, window shape, monotone
acknowledgements, media not reordered, agreement of windows and media). The hand proof was
re-checked in PVS, which found omissions and non-terminating definitions.

Burch and Dill (flushing), Sawada and Hunt (an intermediate trace table, ACL2), Stenning's
protocol, Chkliaev et al.: not read. From memory only: Burch–Dill's abstraction is "run the
pipeline with no new input until empty, then project", which completion functions refine
**[recall]**.

### 2.6 Correspondence to the in-order adapter

| design piece | their object | relation | precise statement |
|---|---|---|---|
| numbering requests | Verdi `processPackets`, `tdNum`; IronFleet `seqno` | **same** | one counter per sender |
| a repeated answer is given once | Verdi `tdSeen` and `reachable_revert_step`; IronFleet tombstone | **special case** | Verdi remembers every number; IronFleet and the adapter need one number, because they deliver in order |
| answers given in asking order | IronFleet `NewSingleMessage` (`seqno == last + 1`); the reorder buffers of 2.3, 2.4; Badban's receiving window | **same rule** | deliver from the head only |
| buffering an early answer | Badban's receiving window; a reorder buffer | **same** | IronFleet has no buffer (window 1) |
| `queue σ = reqs (slots σ) ++ waiting σ` | Badban's `φ`; Verdi's `revertNetwork`; IronFleet's `FindHashTable` | **same kind of map** | state ↦ the queue it stands for, without flushing |
| `Ordered.run-ref` | Verdi `reachable_revert_step`; Hosabettu's diagram | **same shape** | one arrival = `k ≥ 0` reference steps, `k` the length of the drained prefix |
| `Ordered.head-waiting` | Lee–Kang's dequeue precondition; `UnAckedListExceedsNumPacketsAcked` | **same** | after a step the head entry is not complete |
| a slot's number is consecutive from the head | `UnAckedListsSequential`; Verdi `sequence_sane`, `sequence_equality` | **same**, and it is the part `Ordered.agda` assumes by representation | — |
| window | sliding window; buffer capacity; Kahn–MacQueen's anticipation coefficient (section 4.1) | **same** | at most `window` asked and not given back; changing it does not change the result |
| completion functions | — | **mismatch** | see below |
| loss, retransmission, acknowledgements | Verdi does not handle loss; IronFleet and Badban do | not in the design | an answer that never comes is a stall |
| speculation, squash | Lee–Kang | not in the design | — |

Why the completion-function abstraction does not transfer as it stands **[mine]**. It maps a
state to the state after finishing everything in the buffer. In a processor, finishing an
instruction issues no new one. In the adapter, giving an answer to the logic can produce new
requests, so "finish everything" need not end, and its result depends on answers not yet
known. The map that works is the non-flushing one. What does transfer is the decomposition:
one lemma per slot phase, and safety (a prefix) kept apart from liveness (under fairness).

---

## 3. State machines from direct style

### 3.1 Ikebuchi, Erbsen, Chlipala (POPL 2022)

[read: artifact and paper sections 3.3–3.4].

**What is derived.** From a program in a freer monad: a state type (nested sums of products
of saved variables), a step function, an initial state, and a proof, all at once.

```coq
(* src/ClConv.v *)
Inductive t (ret_type : Set) :=
| Eff : forall (e : eff), args e -> (rets e -> t ret_type) -> t ret_type
| Return : ret_type -> t ret_type.

Definition step_type (ret_type state : Set) := state -> forall (e : eff),
    rets e -> (state * option { e : eff & args e }) + ret_type.

(* src/Example.v *)
Lemma ex1_derive : { state & { step & { init | @equiv _ _ _ _ state step init ex1 } } }.
Proof. do 3 eexists. derive' tt. Defined.
```

The state, step and initial state are unification variables that the `derive` tactic fills
while it proves `equiv`. The paper says so: compilation is stated as proving that a related
state machine exists. There is no compiler function and no theorem about one; each program
gets its own certificate.

**The equivalence.**

```coq
Inductive equiv' (ret_type C state : Set)(step : step_type ret_type state) P:
  state -> t C -> option { e : eff & args e } -> Prop :=
| Equiv'Eff : forall s e (a : args e) p next op,
    (forall r, equiv' step P (next r) (p r) (op r)) ->
    (forall r, step s e r = inl (next r, op r)) ->
    equiv' step P s (Eff a p) (Some (existT _ a))
| Equiv'Return : forall s op o, P s op o -> equiv' step P s (Return o) op.

Definition equiv ret_type state (step : step_type ret_type state) init p :=
  exists op s, step init = (fun _ _ => inl (s, op)) /\
    equiv' (ret_type := ret_type) step (fun s op o => (step s = fun _ _ => inr o) /\ op = None) s p op.
```

* Inductive, not coinductive. The paper: the rules require every execution to terminate,
  though runs may be arbitrarily long depending on inputs. Recursion is `nat_rect` and
  `list_rec` (`derive_nat_rect`, `derive_list_rec`); the examples take `fuel`.
* The machine names the *next* effect one step ahead (`op`).
* Final states are stated as equalities of functions (`step s = fun _ _ => inr o`), which is
  where functional extensionality enters.

**The theorem that `equiv` means something.**

```coq
Record bisimulation (R : high_state -> low_state -> Prop) := {
  FinalEquiv : forall high low, R high low -> forall r, high_final high r <-> low_final low r;
  HighSteps : forall high low, R high low -> forall l high', high_step high l high'
              -> exists low', low_step low l low' /\ R high' low';
  LowSteps : forall high low, R high low -> forall l low', low_step low l low'
              -> exists high', high_step high l high' /\ R high' low' }.

Theorem equiv_is_bisimulate : forall init high,
    equiv step init high
    <-> (exists low op, step init = (fun _ _ => inl (low, op))
                        /\ bisimulate high {|State := low; Op := op|}).
```

* Labels are `{EffIs; Args; Rets}`: an effect, its argument, its answer. Strong
  bisimulation of two labelled transition systems: lockstep, for every answer the
  environment could give.
* Hypotheses in scope: `all_effects_possible : forall e, exists r : rets e, True` and
  `an_effect : exists e : eff, True`.
* Coroutines: `equiv_coro` is `equiv'` on the coroutine prefixed by one `yield`. Tables of
  child coroutines are related entrywise (`GenForall2 … equiv_coro`).
* Source language (paper, section 3.3): return, bind of one effect, `let`, `if`, and a
  `fix` specialised to naturals (lists too). No higher-order state, general recursion or
  exceptions, by choice.

**What is and is not admitted** [read].
* `ClConv.v` (2,430 lines; the development the paper cites): no `Admitted`, no `admit`, no
  `Axiom`. It imports `FunctionalExtensionality` and `Eqdep` and uses `inj_pairT2`
  (`eq_rect_eq`). Two standard axioms.
* `Defun.v` (907 lines) is **not in `_CoqProject`**. It is an earlier version for one fixed
  effect. There `equiv_equiv'` is proved and its converse `equiv'_equiv` ends in `Admitted`
  with four `admit`s.
* `TLS.v`: the two `Admitted` and one `Axiom` that `grep` finds are at comment depth 1
  (checked by a scan). The file has 107 `Parameter`s for cryptographic and byte-string
  primitives.
* The paper: the TLS code is not proved against a security property; the Haskell driver
  uses `unsafeCoerce`.

### 3.2 Defunctionalization correctness

| paper | theorem | strength | mechanized |
|---|---|---|---|
| Reynolds 1972 (1998 reprint) [read] | none. Defines the transformation on `FUNVAL`, `ENV`, then `CONT`, with the defining equation `cont(c_new, a) = c_old(a)` | the representations are called correct and not unique; no proof | no |
| Nielsen, BRICS RS-00-47 [read-f] | Theorem 2: `S[[p]] = up(n) ⇒ D[[T[p]]] = up(n)`. Lemma 5 by a logical relation in which ⊥ relates to anything | if the source ends with a number, so does the target; nothing if the source diverges; simply typed, call by value, whole program | no |
| Pottier and Gauthier [read-f] | Thm. 4.3 type preservation (needs GADTs for `apply`). Lemma 5.4 simulation `%`; Thm. 5.5: `p ⇑` implies `⟦p⟧ ⇑`, `p ⇓` implies `⟦p⟧ ⇓` | forward simulation that preserves divergence; untyped semantics (the typed version sketched); whole program | no |
| Huang and Yallop, PLDI 2023 [read] | Cor. 3.15: `· ⊢ M : A ∧ M ⊲* v ⟹ … ⊢ ⟦M⟧ ⊲* v′` with `v′ ≡ v`, at ground types. Thm. 3.18 type preservation; 3.23 type safety; 3.24 consistency | reduction preservation at ground type; whole program | no |
| Danvy and Nielsen; Banerjee, Heintze, Riecke | not read | — | — |

Huang and Yallop, section 2.3 [read], matters for anyone doing this in Agda: the inductive
family that defunctionalization produces, and its `apply`, are rejected by Agda on three
counts, even for a simply typed `compose`: universe checking (a closure type holding a
closure type), positivity (the family indexed by itself), termination (`F3 f g $ x = f $ (g
$ x)` is not structural). They conclude that inductive families are the wrong target and
define a calculus with a label context instead.

The pattern: the general published theorems are whole-program forward simulations or
ground-type result preservation, on paper. The one mechanized result (Ikebuchi et al.) is
per program, a strong bisimulation, for terminating programs.

### 3.3 Async/await and generator transforms

* **Bierman, Russo, Mainland, Meijer, Torgersen, "Pause 'n' Play" (ECOOP 2012)**: paper not
  reached. Its abstract [read-f] says the formal description is deliberately abstract,
  "avoiding descriptions of compiler-generated state machines". So by its own abstract it
  does not prove the state-machine translation. (The partial file's recollection that it
  "presents the translation" is withdrawn.)
* **Rust.** Drodt, "A Complete, Formal Semantics for Rust Source Code" (arXiv 2610.06003,
  October 2026) [read: abstract, introduction] says that no formal semantics of async Rust
  existed before it, and gives a source-level trace semantics of `async` and of Tokio's
  scheduler (fairness). It does not treat the coroutine lowering. Li, Beschastnikh, Summers
  (arXiv 2610.09198) verify progress of async runtimes by static analysis; not the lowering
  either. I found no proof of Rust's coroutine transform.
* core.async `go`, Kotlin's transform: not searched again; the first survey found none.

### 3.4 Correspondence to `plan!`

| design piece | their object | relation | precise statement |
|---|---|---|---|
| a plan (sequential reading) | Ikebuchi `t args rets A` | **same** | the free monad on a signature with dependent answers |
| the generated `Step` enum | Ikebuchi `state` | **same** | one summand per wait point, holding the live variables |
| `next(step, answer)` | `step : state → ∀e, rets e → (state × option next) + result` | **same up to presentation** | theirs also names the next effect |
| "the macro's output behaves as the body" | `equiv`, `equiv_is_bisimulate` | **same intent**, per program | strong bisimulation on labels (effect, argument, answer) |
| the state is plain data | Reynolds's `CONT`; the papers of 3.2 | **same idea** | a closure becomes a tag and its free variables; `apply` becomes `step` |
| `Defun.decode` | Reynolds's `cont(c_new, a) = c_old(a)` | **same** | the meaning of a state is the continuation it stands for |
| `Defun.code-simulates` | Ikebuchi `equiv'` | **same shape** | an inductive relation between a machine state and a term, one case per constructor |
| `Poly.Run.Machine.Sim` versus `bisimulation` | — | **special case** | `Sim` is one-directional; for a deterministic machine and a term the converse follows, and Ikebuchi states it |
| independence groups, `each!` | — | **not covered** by any source here | their sources are sequential |
| `call!` recursion | `nat_rect`/`list_rec` with fuel | **special case** | structural recursion only |
| "a copy of the state resumes" | — | not stated anywhere I read | immediate once `step` is a function |

---

## 4. Deterministic concurrency

### 4.1 Kahn

* **Kahn 1974**: not reached (section 10).
* **Kahn and MacQueen 1977** [read: OCR of a scan; two passages]. The rule for determinacy:
  a program is determinate when the history of every channel is fixed by the program's
  parameters, and this holds if at any time a channel has a single producer, bound to a
  single output port of it; several consumers may share an input line. Section 2.5: each
  channel may be given an *anticipation coefficient* `A(C)`, the number of unconsumed items
  a producer may run ahead; `A(C) = 0` is coroutine mode; the text says these settings will
  not affect the semantics of the program. Section 4 gives proofs by induction on finite
  initial segments, as lemmas only.
* **The Kahn principle with an operational side.**
  * Lynch and Stark (1988) [read-f]. Theorem 2: for a compatible collection of determinate
    port automata, the composition is determinate and its function is the least fixed point
    of the network functional, restricted to the outputs. "Determinate" means the relation
    between input and output histories over *fair* schedules is single-valued. Inputs are
    always enabled; each output action has exactly one producer.
  * Abramsky, "A Generalized Kahn Principle" [read: abstract, statement lines]. States the
    principle (a network of functional nodes computes the least fixed point of its
    equations), generalises it to nondeterministic nodes, and proves it for a class of
    models (Theorem 3.9).
  * Neither is mechanized.

### 4.2 Paulin-Mohring, Kahn networks in Coq

[read: abstract, conclusion, search]. Coq 8.1.

* ω-cpos with an explicit lub function; streams as a coinductive type with values present
  or absent, with no way to decide whether a stream is finite; an order and an equality
  that ignore the absent steps.
* A network is a set of links with one continuous function per non-input link; its
  behaviour is the fixed point of the induced function on histories, continuous in the
  inputs and in the system.
* Examples: Kahn's network; the sieve of Eratosthenes.
* **No operational semantics and no statement about schedules.** (Search for "operational",
  "schedul": no match in the body.) Determinism is by construction of the denotation; the
  Kahn principle is not stated.
* The paper notes that `filter` is the hard case for most stream representations because
  its output is finite or infinite depending on the input.
* Described as constructive; no axiom is mentioned (search: no match).

### 4.3 LVars and LVish

[read: dissertation LaTeX]. Paper proofs and PLT Redex models. Not in a proof assistant.

```
Lemma (Independence). If ⟨S; e⟩ ↪ ⟨S′; e′⟩ (not error), then for all S″ non-conflicting with
  that step and with S′ ⊔ S″ ≠ ⊤:   ⟨S ⊔ S″; e⟩ ↪ ⟨S′ ⊔ S″; e′⟩.

Lemma (Strong Local Confluence). If σ ⟼ σa and σ ⟼ σb, then there exist σc, i, j, π such that
  σa ⟼^i σc and π(σb) ⟼^j σc and i ≤ 1 and j ≤ 1.

Theorem (Determinism). If σ ⟼* σ′ and σ ⟼* σ″, and neither can take a step,
  then there exists π such that σ′ = π(σ″).

Theorem (Quasi-Determinism, λLVish). ... then either there exists π such that σ′ = π(σ″),
  or σ′ = error or σ″ = error.

Theorem (Determinism of Threshold Queries, ch. 5). A threshold query that returns S_a at a
  replica returns S_a at every later execution there, and eventually at every replica,
  assuming eventual delivery and that no replica's state is ever ⊤.
```

* Hypotheses built into the language: every write is a least upper bound; every read is a
  threshold read on a pairwise-incompatible set.
* Chapter 2 presents Independence as a frame rule with `⊔` in place of the separating
  conjunction.
* With freezing, determinism weakens to quasi-determinism: the same answer or an error.

### 4.4 The Par monad, Musketeer, reduction

* **Marlow, Newton, Peyton Jones, "A Monad for Deterministic Parallelism"** [read: 5.2].
  Section 5.2 is, in its words, an informal argument: IVars are never emptied or
  overwritten; a race needs two puts to one IVar, and then one of them cannot complete, so
  `runPar` never returns. No proof.
* **Musketeer** (Moine, Westrick, Tassarotti) [read: abstract and statements]. Rocq, Iris;
  all results mechanized.

  ```
  SISafety e ≜ ∀v σ. (e \ ∅ ⟶* v \ σ) ⟹ Safe e
  Theorem 4.1. If {⊤} e {λ_ _. ⊤} holds, then SISafety e holds.
  Theorem 6.1. If run e {λ_. ⊤} holds, then there exist v, σ with e \ ∅ ⟶* v \ σ.
  Lemma 7.1.  If ∅ ⊢ e : τ ⊣ ∅ (MiniDet), then SISafety e holds.
  ```

  If one execution reaches a value, no execution gets stuck; so one sequential order may be
  verified in place of all.
* **Gangamreddypalli, Enea, Qadeer, "Reduction for Structured Concurrent Programs"** [read:
  abstract, Theorem 1]. Theorem 1: replacing `par-reduce s1 par s2` by `s1; s2` and
  `seq-reduce s` by `atomic s` is a refinement, for well-typed (mover-typed) and terminating
  programs. Implemented in Civl; the metatheory is on paper.

### 4.5 Which design claim each covers

| design claim | covering result | relation | what must hold |
|---|---|---|---|
| order-needing logic behind `Ordered` gets one answer on every schedule | Kahn principle (Lynch–Stark Thm. 2) | **special case** [mine]: each numbered request is a channel with one producer; the adapter reads channels in a fixed order, one at a time | the world is a function of the request; fairness for the whole answer |
| `first!` is not deterministic | Kahn–MacQueen's single-producer rule; a read waiting on two channels is outside the model | **same** | — |
| logic needing no order (`Raced`) gets one answer | LVars Determinism; Li–Lee Cor. 3.5; Gomes `convergence`; `Square.Laws.sound` | **same** | the step commutes; with repeats, is idempotent too |
| independent `ask!`s and `each!` equal the sequential run (`Plans.Core.Sound.exec-is-seq`) | LVars Independence + Strong Local Confluence; Musketeer 4.1 + 6.1; reduction Thm. 1 (par to seq under mover types) | **analogy** | queries commute with queries, answers included (`QueriesCommute`) |
| the window and `Capped` change nothing | Kahn–MacQueen's anticipation coefficient | **same** | untimed; a cap is a schedule |
| a lost answer stalls; nothing overtakes it | quasi-determinism | **analogy** [mine] | the result is the reference run or a prefix of it |
| `map_async` is `map` | Stream Types Thm. 3.3; Kahn | **special case** | no feedback |
| commands reach the world in program order | — | by construction of the barrier | — |

None is mechanized in a form that could be imported: Paulin-Mohring's has no scheduler;
LVars and the Kahn-principle proofs are on paper; Musketeer is about a heap language in
Iris; Gomes et al. is Isabelle.

---

## 5. Record/replay and durable workflows

### 5.1 Burckhardt et al., "Durable Functions: Semantics for Stateful Serverless"

[read-f: the version with proofs; first 100,000 of 114,124 characters].

* **Three models.** High-level (§4): fault-free, an untyped lambda calculus with async/await
  and the Durable Functions primitives. Compute-storage (§5): a durable store and stateless
  workers that may fail or run the same work item concurrently. Replay-based (§6): the
  store holds histories of messages in place of execution states.
* **Theorems.**
  * Thm. 5.3: the relation between the compute-storage model and the high-level model is a
    weak simulation, with commit messages hidden. One direction.
  * Thm. 6.4: the compute-storage and replay-based systems are bisimilar.
  * Lemma 6.5 (Deterministic Replay): if a history replays to two states, they are equal.
  * Lemma 6.6 (Record/Replay): a recording execution from a history that replays to `x`
    yields a history that replays to the resulting `x′`.
  * Lemma 6.7 (Transparency of Recording): a recording execution is a regular one, and a
    regular one can be carried out as a recording one.
* **Determinism** comes from the object language: Lemma 6.5 is proved for a deterministic
  calculus, and the paper notes that mainstream languages give no such guarantee. Section
  3.5 asks that orchestration code be deterministically replayable.
* **Divergence** between a history and the code replaying it is not modelled.
* A work item may be attempted by several workers; only one commit succeeds. Section 4.5:
  external calls can be duplicated; they are excluded from the compute-storage model.
* Hand proofs in an appendix.

### 5.2 Netherite, Temporal

* **Netherite** (arXiv 2103.00033) [read: two passages]. It says at-least-once delivery
  with idempotent effects does not hide faults when re-execution is nondeterministic: the
  second run may write somewhere else, and both effects remain. It defines "causally
  consistent commit" over execution graphs (a re-executed work item's internal effects are
  aborted), and says it does not assume determinism of tasks or steps. No proof.
* **Temporal's documentation** [read: the docs source]. A workflow must make the same
  workflow API calls in the same sequence given the same input. Commands are produced by
  API calls; on replay each emitted command is compared with the event at the same position
  in the history; for an activity the event must be an activity-scheduled event with the
  same activity name; a mismatch ends with a non-determinism error. Listed as safe to
  change: input parameters and timeouts of activities, a timer's duration. So the check
  compares the kind and identity of a command, not its arguments. An informal description
  of a check, not a model.

### 5.3 Ramalingam and Vaswani, "Fault Tolerance via Idempotence" (POPL 2013)

[read-f]. Proof sketches.

* λFAIL: a lambda calculus with tables and atomic blocks over one table; agents may crash;
  clients retry.
* Def. 2.1 (observational idempotence): every execution with failures and retries has an
  ideal execution with the same observations. Def. 2.3 (failfree): weak bisimilarity of the
  standard and ideal semantics.
* The idempotence monad: a computation carries `(guid, tc)`; a step runs in one table
  transaction that looks up `(guid, tc)`, returns the stored result if there is one, and
  otherwise runs the step, stores the result and increments the counter.
* Thm. 3.4: a well-typed program in the monad is observationally idempotent. Thm. 3.7: it
  is failfree. Thm. 3.9: the monadic translation of a λFAIL program is a failfree
  realization of it.
* Hypotheses: unique ids; the memo and the effect in the same table, atomically; no
  nondeterminism in the language; clients retry.

### 5.4 Correspondence to the design

| design piece | their object | relation | precise statement |
|---|---|---|---|
| `Race.Loop.live-is-replay` | DF Lemma 6.6 with 6.5 | **same** | the state after a live run is the replay of its log |
| `Race.replay-determined` | DF Lemma 6.5 | **same** | the state is a function of the log |
| determinism of the logic | DF: a deterministic calculus; R–V: no nondeterminism in λFAIL; Temporal: asked of the user | **same hypothesis, enforced differently** | in the design the logic is a step function on plain data |
| divergence detection | Temporal's command/event comparison | **same check, informally** | DF does not model it; no formal model found |
| the request number | R–V `(guid, tc)`; Temporal's event position | **same role** | a key that makes a repeated delivery recognisable |
| the adapter gives a repeated answer once | R–V Thm. 3.4 | **mismatch in what is made single** | R–V make the *effect* happen once, by logging in the effect's own transaction. The adapter makes the *answer* arrive once. The gap is the design's "an effect can happen while its answer says it failed" |
| `Idempotent` means "the same step again" | Netherite: idempotence does not help if the retry is a different step | **same caution** | the crate's doc: what repeats is a step, not a value |
| crash recovery by storing `Step` | DF's compute-storage model | **same** | state-is-data gives model 2 without model 3 |

---

## 6. Cancellation

### 6.1 What each source states

* **Marlow, Peyton Jones, Moran, Reppy, "Asynchronous Exceptions in Haskell" (PLDI 2001)**
  [read: OCR; section 5.3 and the conclusion]. The rule of section 5.3: an operation that
  may wait indefinitely for a resource may receive asynchronous exceptions even inside
  `block`, but only while the resource is unavailable. Consequence drawn in the text:
  `takeMVar` can be interrupted up to the point where it acquires the MVar, and not after.
  `timeout t a = either (sleep t) a`, with nested timeouts composing. **Nothing is proved.**
  The conclusion hopes for proofs and names two theories, an equational one and a
  "commitment ordering"; it says that work is at a very early stage.
* **Tomé Cortiñas, Vassena, Russo, "Securing Asynchronous Exceptions"** [read-f]. About
  3,000 lines of Agda; postulates not mentioned. A calculus with `throwTo`, `mask`, `fork`,
  MVars, `catch` over the MAC information-flow library. Lemma 1: reduction is
  deterministic. Lemma 2 (erased simulation): a step by a thread the attacker cannot
  observe leaves the configuration attacker-equivalent. Theorem 1: progress-sensitive
  noninterference. Erasure turns a `throwTo` aimed at an unobservable thread into one whose
  exception is dropped. The nearest *mechanized* statement to "cancelling something nobody
  observes changes nothing"; but "observes" means "is at a level the attacker reads".
* **Trio's documentation** [read]. For every cancellable primitive: raising `Cancelled`
  means the operation "did not happen". A cancelled `send` sent nothing; a cancelled `recv`
  lost nothing. Exceptions are documented one by one; cleanup operations do a minimum of
  cleanup first. Nested scopes: a `Cancelled` belongs to one scope and stops there.
* **kotlinx.coroutines** [read: `CancellableContinuation.kt`]. *Prompt cancellation*: if the
  job is cancelled while the continuation is suspended, it will not resume successfully,
  even if `resume` was already called and not yet run. For a value that is a resource,
  `resume(value, onCancellation)` guarantees that either the value is returned or
  `onCancellation` is called with it.
* **CQS** (Koval, Khalanskiy, Alistarh) [read: introduction, section 3]. Iris/Coq
  specifications for a queue of waiters with cancellation. In simple mode a `resume` that
  meets a cancelled waiter fails. In smart mode the cell goes to a `REFUSE` state and the
  value is handed back through `completeRefusedResume`, so `resume` never fails. The
  introduction says FIFO order is not shown formally.
* **Oxide RFD 400** (Rain Paharia) [read-f]. *Cancel safety*, local: a future that can be
  dropped before completion with no implications for the rest of the system. *Cancel
  correctness*, global: the system behaves correctly given that futures may be cancelled;
  violated only when a cancel-unsafe future exists, is cancelled, and the cancellation
  breaks a property (data loss, invariants across await points, cleanup, fairness).
  Harmless cases named: `sleep` (self-contained); a footnote's "self-contained and
  read-only" operations; idempotent operations, which can be retried; `recv` (a message or
  nothing), against `send` (the value is lost). No biconditional.
* **Oxide RFD 397** (David Pacheco) [read-f]. The incident: a task aborted between taking a
  value out of a mutex-guarded `Option` and putting the new one back. It objects to
  defining cancel safety by "may the future be recreated": a future can corrupt state even
  if never retried. It gives no general condition; the audit rule is that a future may
  return at any await point.
* **N. J. Smith, "Notes on structured concurrency"** [read-f]. A nursery block does not exit
  until every task in it has exited; a failed child cancels its siblings and the parent
  waits; a cancelled task always gets to run cleanup. Informal; no condition for safe
  cancellation; a proof of expressive equivalence with `go` is promised, not given.
* A formal calculus of structured concurrency with cancellation: not found. The reduction
  paper of section 4.4 has structured `par` and no cancellation.

### 6.2 Three prior conditions, and the design's

The sources contain three different sufficient conditions for "cancelling this is not
seen" **[mine: the grouping]**:

1. **It did nothing.** Read-only, self-contained (RFD 400's footnote).
2. **It did not happen.** The cancel and the operation are one atomic choice: either the
   operation completed and its result is delivered, or nothing was done (Trio's rule; Tokio
   `recv`; Marlow's "only while the resource is unavailable"; Kotlin's `onCancellation` and
   CQS's refuse, which hand a raced value back).
3. **It will be done again.** Idempotent and retried (RFD 400).

`Cancel.agda` [read] proves the first and refutes a weaker reading:

* `Cancel.QueryNotEnough`: `Hit` commutes with every query and increments a counter; a later
  `Report` answers 1 if the orphan ran and 0 if it was cancelled. So "the orphan is a query"
  (commutes with queries) is too weak.
* `Cancel.World.orphan-readonly`: if `∀ d → nxt q d ≡ d`, not running `q` changes no later
  answer and not the world. `Cancel.World.readonly⇒commute`: read-only queries commute.
* `Cancel.Logic.dead-arrivals-invisible`: an arrival that changes nothing and asks nothing can
  be removed from any log.
* `Cancel.cancelled-exit`: a stream with arrivals removed is a part (`SoFar`); it meets exactly the
  needs that are not refused and do not need the whole.

| the design's parts | prior statement | relation |
|---|---|---|
| the orphan is read-only | RFD 400: "self-contained and read-only" | **same**, theirs in prose |
| the orphan's answer is dead to the logic | Securing Async. Exceptions, Lemma 2; Kotlin's prompt cancellation (a raced answer is not delivered) | **analogy** |
| the consumer does not need the whole | RFD 400: cancel correctness as a global property | **analogy**: theirs is "no system property breaks"; the design's is a clause of a type |
| a cancel racing with an answer | Kotlin `onCancellation`; CQS smart cancellation; Trio's rule | **not in the design yet**. With numbered answers a late answer is a `Dead` arrival **[mine]**; if it carries a resource, someone must still close it, which the model does not say |
| "it did not happen" (condition 2) | Trio | **not in the design**: it needs the world to offer an atomic cancel; the design's loop only drops the request |
| "idempotent, so retry" (condition 3) | RFD 400 | **not the design's condition**: an orphan is by definition not retried |

No source gives a theorem "cancelling X is unobservable if and only if …". The design's
three-part condition is sharper than the prose sources, and the refutation of "query is
enough" is new as far as I read. What the sources add is condition 2, which is weaker than
read-only on the world side and is what real cancellable primitives promise.

---

## 7. Answers

### (a) The closest existing formal treatment of the Boom contract lattice, and what the crate adds

**Closest system: Hydro** (hydro-project/hydro b2c65c8). In Rust,
`Stream<T, L, Bound, Order, Retries>` with sealed markers, a computed minimum, weakening
maps, and a bound at each consumer. In Lean (`hydro_lean/Hydro/Grades.lean`, added
2026-11-11): four quotient carriers, one per corner, the stutter corner included, and a
fold that exists only with the corner's obligation.

**Closest papers.** Fegaras and Maier (TODS 2000): the order `ψ(⊗) ⊆ ψ(⊕)` on property sets
`⊆ {C, I}` as a compile-time rule, with all four property sets inhabited (the vector monoid
has `{I}`). Data-trace types (PLDI 2019): the order clause, per-key order included, as
Mazurkiewicz-trace types. Meertens (1986) for the rule.

**What the crate adds, as far as I read:**

1. **Exactness, mechanized.** `Square.Laws.exact`: a fold is blind to a corner's relation
   exactly when its step keeps that corner's laws. Every mechanization read has the
   sufficient direction only. Li–Lee have both directions on paper, for a merge.
2. **The fourth corner told apart from the band.** `Square.stutter-exact` and
   `Square.not-a-band`. Hydro Lean has the same corner by definition; Fegaras–Maier and (by
   inference) Bunkenburg have the band. No source compares them.
3. **The corner relations from generators.** `Square.Same` is generated by `swap` and `retry`,
   and `Square.set-exact`, `Square.stutter-exact` derive the characterisations. Hydro Lean
   defines the classes by their characterisations.
4. **Finiteness as a lattice.** Subsets of {halts, stalls, endless} under inclusion, against
   Flo's and Hydro's two points. `stalls` as an atom, "never ends" as a need, and the
   refusal of the empty set have no counterpart.
5. **Adapters as relations on atoms**, with image and universal preimage adjoint
   (`Lattice.galois`). Not found.
6. **The exit clause**, and its tie to order (`Cutting`). Not found as a clause.
7. **Keyed order at several levels** (`Per` nested, `AfterRekey`, `Keyed.rekey-demotes`). Hydro
   and data-trace types have one level.
8. **The four clauses as one product order with one `Satisfies`.** Each source has one or
   two clauses.
9. **`--safe --without-K`, builtins only, no quotients.** Hydro Lean is classical and uses
   `Quot.sound` and `propext`; Cubical needs cubical.

**What prior work has that the crate does not:** machine-checked laws of user closures
(Hydro's Verus obligations generated from the closure body); commutativity conditional on a
pairwise fact (Hydro `Pre`, mathlib `noncommFoldr`, stdpp's `_strong` lemmas); laws up to a
preorder (stdpp); an arbitrary dependence relation in place of keys (data-trace types); a
growth order per corner with "appending grows the class" (Hydro `PoolLe`).

### (b) The adapter theorem, in the style of the best prior proof

Style: Verdi's `reachable_revert_step` (a stuttering forward simulation through a function,
on inductive invariants), with Badban et al.'s target (a FIFO queue) and IronFleet's
invariants on numbers.

* **Specification `Fifo`.** State `(s, q)`, `q` a list of requests. One step: if
  `q = r ∷ q′`, emit `w r` and go to `(s′, q′ ++ new)` where `(s′, new) = step s (w r)`.
* **Implementation.** State `σ = (logic, slots, waiting, next)`. A step is `arrive i σ` for
  any number `i`.
* **Abstraction** (non-flushing). `α σ = (logicOf σ, reqs (slots σ) ++ waiting σ)`.
* **Invariants**, inductive over `arrive`:
  * `I1` consecutive: slot numbers are consecutive and end at `next − 1` (IronFleet
    `UnAckedListsSequential`; Verdi `sequence_sane`).
  * `I2` unique: a number determines its request (Verdi `sequence_equality`).
  * `I3` head: after every step the head slot has not arrived (`HeadWaiting`; IronFleet
    `UnAckedListExceedsNumPacketsAcked`; the reorder buffer's dequeue rule).
  * `I4` window: `length slots ≤ window`, and `waiting` is non-empty only if the window is
    full.
  * `I5` honest bin: an arrived slot holds `w` of its own request.
* **Theorem (safety).** For every `σ` satisfying the invariants and every `i`, there is
  `k ≥ 0` such that `Fifo` takes `k` steps from `α σ` to `α (arrive i σ)` and emits exactly
  what `arrive i σ` gives the logic. `k = 0` when `i` is a repeat, a number never asked, or
  not the head.
* **Corollary.** For every schedule, what the logic is given is a prefix of the `Fifo` run
  from `α σ₀`.
* **Theorem (liveness, under fairness).** If every number in flight eventually occurs in the
  schedule, the prefix is the whole run. (Hosabettu and Badban both keep this apart and rest
  it on fairness.)
* **Hypothesis.** `w` is a function of the request. With a world that has state: requests in
  flight together commute, answers included.

Against `Ordered.agda`:

| item | `Ordered.agda` | gap |
|---|---|---|
| safety | `Ordered.arrive-ref`, `Ordered.run-ref`: `ref (length given + n) … ≡ given ++ ref n …` | none. It is the same theorem in equational form; `k` is `length given`. It is stated for every `σ`, not only reachable ones, so it needs no invariant |
| corollary | `Ordered.ordered-prefix` | none |
| `I3` | `Ordered.head-waiting` | none |
| liveness | `Ordered.ordered-whole` (nothing left ⇒ the whole), `Ordered.NoFeedback.map-async-is-map` (no feedback, every number occurs) | with feedback, "fair schedule ⇒ whole" is not proved |
| `I1`, `I2` | not stated: a slot carries its own number, and `mark` marks every slot with that number | the model cannot show Rust's offset arithmetic (`head + offset`) finds the right slot. This is where Verdi and IronFleet spend their invariants |
| `I4` | not proved (REPORT says so) | `fill` enforces it; a three-line lemma |
| `I5` | by construction | a dishonest bin cannot be expressed |
| world with state | not covered | open |

One point where the Agda statement is stronger than the prior proofs: it holds for every
schedule including numbers never asked and answers for slots already given back, with no
reachability hypothesis. Verdi's simulation holds on reachable states only.

### (c) The `plan!` correctness theorem, by analogy

Style: Ikebuchi et al.'s `equiv` and `equiv_is_bisimulate`. `Poly.Run.Machine.Sim` is
already their `equiv'` without the one-step look-ahead.

* **Source.** The plan as a term: a free monad whose node is a *group* (the requests written
  before any of their answers is used: consecutive independent `ask!`s, or one `each!`) with
  a continuation from the group's answers in program order.
* **Target.** `(State, init, step)`, `State` first-order data, `step` one fixed function.
* **Theorem.** For every plan `p` and arguments `a`, the labelled transition system of the
  machine from `init a` and that of the term `p a` are strongly bisimilar, on labels (the
  group asked, the answers given), with equal results at the end.
* **Hypotheses.** Every request has some answer (their `all_effects_possible`). No loops.
  For `call!`: fuel, or a coinductive bisimulation in place of the inductive relation.
* **Corollaries.** (1) Against any world, running the machine gives the term's result
  (`Poly.Run.Machine.machine-runs-plan`). (2) A copy of the state resumes to the same end, because
  `step` is a function of the state.
* **Form.** Two choices.
  * Per program, a certificate the macro emits, as in Ikebuchi et al. Nothing about the
    macro is proved; each expansion is.
  * Once for all, over a small source language. Then the statement is Pottier and
    Gauthier's Lemma 5.4 (each source step matched by at least one target step), which also
    preserves divergence, and the Agda proof must avoid the family-indexed-by-itself
    encoding that Huang and Yallop show Agda rejects. `Defun.Code` avoids it by being
    first-order from the start (code and an environment), which works because a plan's
    continuations are not first-class values.

Against `Defun.agda`: `Defun.code-simulates` is this theorem for straight-line code with branches
and one request per node. It needs no functional extensionality (Ikebuchi's needs it,
because their final states are equalities of functions). Open: groups and `each!`; `call!`;
`first!`; the two-sided statement written out (it follows, since both sides are
deterministic given the answer, and is not stated).

### (d) The replay theorem and its hypothesis

Style: Durable Functions, Lemmas 6.5–6.7.

* **Theorem (record/replay).** For every logic `step`, world and schedule, the logic's state
  after a live run equals `feed step s₀ log`, `log` the numbered arrivals of that run.
  (`Race.Loop.live-is-replay`; DF Lemma 6.6.)
* **Corollary (deterministic replay).** Two runs with the same log end in the same state.
  (`Race.replay-determined`; DF Lemma 6.5.) The Agda version is stronger in one respect:
  the two runs may be against different worlds with different state types.
* **Hypothesis.** The logic is a function of its state and the arrival. In Agda this is the
  type of `step`. In Rust it is a claim about the machine's code. DF gets it from a
  deterministic calculus; Temporal asks it of the user and checks at replay; Netherite does
  not assume it and rolls back instead.
* **Not stated or proved in any source read: divergence detection.** A statement to prove:
  let `check : S → Log → Maybe S` replay the log, failing when an entry's number is not
  outstanding or its request differs from the one the logic asked under that number. Then
  (1) *no false alarm*: on the log of a live run of the same logic, `check` succeeds with
  the live state; (2) *realizability*: if `check` succeeds, some world and schedule produce
  that log from that logic. Temporal's check is weaker than this `check` by design (it
  compares a command's kind and name, not its arguments), so (2) fails for it.

### (e) The cancellation condition

Cancelling an orphaned request is unobservable when all three hold:

1. **World:** the request is read-only, **or** the world's cancel is atomic (the request
   either completed or did not happen).
2. **Logic:** its answer is dead (it would change no state and ask nothing).
3. **Contract:** the consumer's need does not require the whole (`Cancel.cancelled-exit`).

Against prior statements: read-only is RFD 400's footnote case; the atomic alternative is
Trio's rule for every primitive and Marlow et al.'s rule for interruptible operations; (2)
is Kotlin's prompt cancellation and resembles the unobservable-thread case of the Agda
noninterference proof; (3) is a typed form of RFD 400's cancel correctness. "The request is
a query" (commutes with queries) is not enough: `Cancel.QueryNotEnough`. "Idempotent" is
not enough either without a retry. No source gives a necessary-and-sufficient condition;
Marlow et al. prove nothing; CQS verifies a mechanism, not a condition for its
invisibility. `Cancel.agda` proves the read-only branch of (1), and (2) and (3). The atomic
branch is not modelled.

### (f) What the Agda effort should cite, port, or prove

**Cite.**
* Meertens 1986 §5 and Gibbons, "Comprehending Ringads" §2.3, §3.1, for the hierarchy and
  the fold rule. Not Bird's PRG-56, not "Calculating Functional Programs".
* Fegaras and Maier 2000 §2 (the order and the typing rule) and §5.3 (a monoid with `{I}`).
* Mamouras et al. 2019 for `Per` and `Square.Keyed`.
* Hydro (`stream/mod.rs`, `properties/mod.rs`, `hydro_lean/Hydro/Grades.lean`) as the
  nearest system, with its date; Flo for boundedness.
* Cubical `FiniteMultiset`, `ListedFiniteSet`; Choudhury and Fiore; Frumin et al.; mathlib
  `Multiset.foldr`, `Finset.fold_insert_idem`; math-comp `perm_big`, `eq_big_idem`; stdpp
  `set_fold_proper`, as the same sufficiency theorem.
* Li and Lee Thm. 3.3 next to `Laws.complete`.
* Verdi `SeqNumCorrect.v`; IronFleet `SingleDelivery.i.dfy`; Badban et al.; Hosabettu et
  al., for the adapter.
* Ikebuchi et al. `ClConv.v`; Reynolds for `CONT`; Pottier and Gauthier Lemma 5.4; Huang
  and Yallop §2.3, for `plan!`.
* Kahn and MacQueen (single producer; anticipation coefficient); Lynch and Stark for the
  Kahn principle; Kuper's dissertation; Musketeer, for determinism.
* Durable Functions Lemmas 6.5–6.7; Ramalingam and Vaswani Thm. 3.9; Netherite's remark on
  idempotence and nondeterminism; Temporal's documented check.
* Trio's rule, RFD 400's two definitions, Kotlin's prompt cancellation, for cancellation.

**Port (statements, not code).**
* IronFleet's `UnAckedListsSequential` and Verdi's `sequence_equality` as lemmas `I1`, `I2`
  in `Ordered.agda`, with slots found by offset, removing the "representation choice"
  comment.
* Ikebuchi's two-sided `bisimulation` record, as a stated corollary of `Sim`.
* Hydro Lean's `PoolLe` and `destutter_append_prefix` ("appending arrivals grows the
  class"), as the semantic content the exit clause now lacks at each corner.
* Hydro's conditional obligation `Pre` (or stdpp's "for members present") if the crate ever
  wants "commutes on the items that can occur".
* Trio's rule as a second world-side hypothesis for cancellation: `Atomic q` beside
  `ReadOnly q`.
* Data-trace types' dependence relation, if `Per` is ever generalised beyond keys.

**Prove, because no source has it.**
* The adapter theorem (b) against a world with state, and fair-schedule liveness with
  feedback.
* Plan-to-machine for groups, `each!` and `call!` (c).
* Divergence detection (d): no false alarm, and realizability.
* The cancellation condition (e) as one theorem with a converse per part. Two of the
  counterexamples exist (`QueryNotEnough`, `CommandOrphan`).
* The parts of the lattice with no prior treatment, which are in the crate already:
  finiteness as a powerset with adapter relations; the exit clause; nested `Per`.

---

## 8. Corrections to the first survey (`PRIOR-WORK.md`)

| first survey said | what I found |
|---|---|
| The four-clause contract lattice and admission by `Satisfies` are "not found" | **Wrong for two clauses, overstated for a third.** Order × repeats with a compile-time provides/needs check is in Fegaras–Maier (2000), in data-trace types (2019, order only, with keys) and in Hydro (Rust types; a Lean model of all four corners). Boundedness as a two-point clause is in Flo and Hydro. Not found: the exit clause, three-atom finiteness, adapter relations, the product of four, the mechanized converse. |
| The pieces of the lattice are CRDT convergence, CALM, schedule-independent safety, finiteness as well-founded versus coinductive trees | It missed the Boom literature, monoid comprehensions, data-trace types, free commutative monoids and finite sets in Cubical Agda, Coq and Lean, bigop, stdpp, and Hydro. |
| Ikebuchi et al.: the clone has `Admitted` in `Defun.v` and `TLS.v`, and an `Axiom` in `TLS.v` | `Defun.v` is not in `_CoqProject`; it is superseded. The `Admitted` and `Axiom` in `TLS.v` are inside comments. `ClConv.v` has no admits; it uses functional extensionality and `inj_pairT2`. |
| Ikebuchi et al.: "a per-program proof", no statement | The statement is `equiv`; `equiv_is_bisimulate` proves it equivalent to strong bisimulation of labelled transition systems; terminating programs only. |
| Verdi: `SeqNumCorrect.v` "relates the wrapped system back to the original; proofs not studied" | A stuttering simulation from the duplicating network to the non-duplicating one through `revertNetwork`, on three invariants. Functional extensionality. It does not order, and it keeps every number seen. |
| No mention of IronFleet's delivery layer | It is the nearer proof: exactly once *and* in order, by accepting only `last + 1`. |
| Hosabettu et al.: prover not named | PVS. The flushing abstraction does not transfer, because the adapter has feedback. |
| Durable Functions: whether proofs are mechanized is not stated | Hand proofs. Three models. The fault-tolerant model is only simulated by the ideal one (Thm. 5.3); bisimilarity (Thm. 6.4) is between the two implementation models. Divergence is not modelled. |
| Paulin-Mohring: "analogy (determinism by continuity)" | Correct, and sharper: no operational semantics, so no scheduling theorem. The operational Kahn principle is Lynch and Stark's, on paper. |
| LVars: "paper proofs, I believe" | Confirmed from the dissertation sources. |
| Huang and Yallop: prover not stated | No mechanization. Its section 2.3 is a warning for an Agda formalisation. |
| "No formal statement of 'cancelling an orphaned query is safe' found" | Still true, and the statement is false as worded (`Cancel.QueryNotEnough`). Prose statements exist: Trio's "did not happen", RFD 400's read-only footnote. |
| Securing Asynchronous Exceptions: "about 2020" | The text fetched gives no year. |

Corrections to the brief's own assumptions: Bird's PRG-56 and Gibbons's "Calculating
Functional Programs" do not present the Boom hierarchy; mathlib's `Finset.fold` does not
require idempotence (only the `_idem` lemmas and `sup` do); `Multiset.foldr` requires
`LeftCommutative`, as the brief said; I found no paper titled "Symmetries in free
commutative monoids"; "Pause 'n' Play" by its abstract avoids the state machine.

## 9. What was kept, fixed and discarded from the partial file

**Kept after re-checking against the text** (now [read] where the partial file had
[fetch]): Cubical, Choudhury–Fiore, mathlib, math-comp, Hydro (Rust and Lean), Verdi,
Ikebuchi (artifact and paper), LVars, Gibbons (both), Bird, Li–Lee, Flo, Stream Types, Lee
and Kang, Huang–Yallop, Paulin-Mohring, Musketeer, Netherite, CQS, Marlow et al.

**Kept as [read-f] after a second fetch agreed:** Meertens, Fegaras–Maier (with one
correction), Hosabettu, Badban, Pottier–Gauthier, Nielsen, Durable Functions, Ramalingam
and Vaswani, Securing Asynchronous Exceptions, RFD 397, RFD 400, Smith.

**Fixed.**
* Fegaras–Maier: "no monoid that is idempotent and not commutative" was wrong (the vector
  monoid, §5.3). The correspondence table and the verdict on the fourth corner changed.
* Lee and Kang: "about 64,000 lines" and "the specification takes zero or more steps" are
  not in the text; replaced by what sections 2.3, 3.4, 4.2, 4.5 say.
* Bierman et al.: the recollection that the paper presents the translation is replaced by
  the abstract's statement that it avoids the state machines.
* stdpp: was "not reached, recalled"; now read. `set_fold` has no law at its definition.
* Cubical: `CountExtensionality.agda` added.
* Kahn: the Brock-thesis account is replaced by Kahn–MacQueen itself and by Lynch–Stark.
* Temporal: now read from the documentation's source; the point that the check ignores
  arguments is added.
* Cancellation: Trio and Kotlin added from their sources; the "three conditions" grouping
  is new; the claim that no source has the atomic condition is corrected.
* Marks: `[fetch]` renamed `[read-f]`; every "[read]" now has a line range in the ledger.

**Discarded as unconfirmed:** the notes on withoutboats, on Danvy and Nielsen's contents,
on Chkliaev et al., on Brock's thesis, on Colyer's bit codes beyond what the blog fetch
returned, on Temporal's "changing a timer and an activity" example beyond the docs text.

**New in this pass:** IronFleet's delivery layer; data-trace types; Frumin et al.; stdpp;
Datafun's rule; Gomes et al.; Shapiro et al.; Reynolds; Kahn–MacQueen; Lynch–Stark;
Abramsky; the Par monad; the reduction paper; Drodt on async Rust; Trio; Kotlin; the dates
of Hydro's pieces.

## 10. Not reached, and what I tried

* **Bunkenburg, "The Boom Hierarchy".** Springer redirects the PDF to idp.springer.com
  (refused). theses.gla.ac.uk refused. Abstract page and a blog summary only. The claim
  about code `1101` is my inference.
* **Kahn 1974.** Not on HAL under the ids I tried; Springer and typeset.io not downloadable.
  Its content is taken from Kahn–MacQueen, Paulin-Mohring, Lynch–Stark and Abramsky.
* **Meertens; Fegaras and Maier; Nielsen; Pottier and Gauthier; Badban et al.; Securing
  Asynchronous Exceptions; RFD 397 and 400; Smith; Durable Functions; Ramalingam and
  Vaswani; data-trace types; Lynch and Stark.** Hosts refused by the proxy (list in section
  0); read through the fetch tool only. For Meertens, Fegaras–Maier, Badban and Durable
  Functions the tool also cut the tail.
* **Hosabettu et al.; Bierman et al.; Burch and Dill; Sawada and Hunt; Banerjee, Heintze,
  Riecke; Chkliaev et al.** Springer. The first through the fetch tool; the second by
  abstract; the rest not at all.
* **Danvy and Nielsen.** brics.dk and tidsskrift.dk refused; not fetched again.
* **Bloom^L, LVish POPL 2014, Elizarov, core.async, withoutboats, Stenning.** Not tried
  beyond a search; no reachable copy found in the time.
* **Read in part only** (see the ledger): Hydro Lean outside `Grades.lean`; IronFleet's
  proof files; Choudhury–Fiore's proofs; CQS after section 3; Stream Types' appendix;
  Abramsky; Joram and Veltri; DBSP; Kahn–MacQueen (a poor scan); `execution.rs` 200–1729
  by declaration; `Meet`, `Lattice`, `Keyed` by header.
* **A dating limit.** The crate's repository history starts 2026-11-15 (squashed), so I
  cannot say from git whether its four corners predate Hydro Lean's (2026-11-11). Hydro's
  Rust markers are older (2024–2025).

## 11. Sources

Clones (commit, date of newest commit):

* agda/cubical 8f0a71b (2026-11-19): https://github.com/agda/cubical
* vikraman/generalised-species f3527fa (2022-07-28): https://github.com/vikraman/generalised-species
* nmvdw/HITs-Examples c6f756a (2017-10-11): https://github.com/nmvdw/HITs-Examples
* leanprover-community/mathlib4 49037fd (2026-11-20): https://github.com/leanprover-community/mathlib4
* math-comp/math-comp 1cf2337 (2026-11-19): https://github.com/math-comp/math-comp
* iris/stdpp b4dc05b (2026-11-18): https://gitlab.mpi-sws.org/iris/stdpp
* rntz/datafun 4effe54 (2022-06-21): https://github.com/rntz/datafun
* hydro-project/hydro b2c65c8 (2026-11-20): https://github.com/hydro-project/hydro
* uwplse/verdi 7e1641b (2026-01-27): https://github.com/uwplse/verdi
* microsoft/Ironclad 2fe4dcd (2023-06-02): https://github.com/microsoft/Ironclad
* mit-plv/certifying-derivation-of-state-machines-from-coroutines 3bd8f71 (2021-10-30): https://github.com/mit-plv/certifying-derivation-of-state-machines-from-coroutines
* lkuper/dissertation 3be95ec (2017-10-10): https://github.com/lkuper/dissertation
* temporalio/documentation 9d8981c (2026-11-19): https://github.com/temporalio/documentation
* python-trio/trio c327959 (2026-11-18): https://github.com/python-trio/trio
* Kotlin/kotlinx.coroutines 7f4d6cf (2026-11-18): https://github.com/Kotlin/kotlinx.coroutines

Downloaded and read as text:

* Choudhury, Fiore: https://arxiv.org/abs/2110.05412
* Bird, PRG-56: https://www.cs.ox.ac.uk/files/3378/PRG56.pdf
* Gibbons, Calculating Functional Programs: https://www.cs.ox.ac.uk/people/jeremy.gibbons/publications/acmmpc-calcfp.pdf
* Gibbons, Comprehending Ringads: https://www.cs.ox.ac.uk/jeremy.gibbons/publications/ringads.pdf
* Li, Lee: https://arxiv.org/abs/2504.01141
* Keeping CALM: https://arxiv.org/abs/1901.01930
* Shapiro et al.: https://inria.hal.science/inria-00555588
* Gomes et al.: https://arxiv.org/abs/1707.01747
* Flo: https://arxiv.org/abs/2411.08274
* Stream Types: https://arxiv.org/abs/2307.09553
* Joram, Veltri: https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2023.20
* DBSP: https://arxiv.org/abs/2203.16684
* Lee, Kang: https://arxiv.org/abs/2607.18727
* Ikebuchi, Erbsen, Chlipala: https://adam.chlipala.net/papers/CoroutinesPOPL22/CoroutinesPOPL22.pdf
* Huang, Yallop: https://arxiv.org/abs/2304.04574
* Reynolds: https://homepages.inf.ed.ac.uk/wadler/papers/papers-we-love/reynolds-definitional-interpreters-1998.pdf
* Drodt: https://arxiv.org/abs/2610.06003 ; Li, Beschastnikh, Summers: https://arxiv.org/abs/2610.09198
* Kahn, MacQueen: https://inria.hal.science/inria-00306565
* Paulin-Mohring: https://inria.hal.science/inria-00431806
* Abramsky: https://arxiv.org/abs/1112.0427
* Marlow, Newton, Peyton Jones (Par monad): https://simonmar.github.io/bib/papers/monad-par.pdf
* Musketeer: https://arxiv.org/abs/2511.23283
* Gangamreddypalli, Enea, Qadeer: https://arxiv.org/abs/2601.13341
* Netherite: https://arxiv.org/abs/2103.00033
* Marlow et al., Asynchronous Exceptions: https://simonmar.github.io/bib/papers/async.pdf
* CQS: https://arxiv.org/abs/2111.12682

Through the fetch tool only:

* Fegaras, Maier: https://lambda.uta.edu/tods00.pdf
* Meertens: https://www.kestrel.edu/people/meertens/publications/papers/Algorithmics.pdf
* Bunkenburg, abstract: https://link.springer.com/chapter/10.1007/978-1-4471-3236-3_1 ; Colyer: https://blog.acolyer.org/2014/11/06/the-boom-hierarchy/
* Mamouras et al.: https://www.cis.upenn.edu/~alur/PLDI19.pdf
* Hosabettu, Srivas, Gopalakrishnan: https://link.springer.com/content/pdf/10.1007/3-540-48683-6_7.pdf
* Badban et al.: https://satoss.uni.lu/jun/papers/FAC05.pdf
* Pottier, Gauthier: http://gallium.inria.fr/~fpottier/publis/fpottier-gauthier-hosc.pdf
* Nielsen: https://www.brics.dk/RS/00/47/BRICS-RS-00-47.pdf
* Bierman et al., abstract: https://link.springer.com/chapter/10.1007/978-3-642-31057-7_12
* Lynch, Stark: https://bsd7.cs.stonybrook.edu/~stark/REPORTS/ioauto.pdf
* Durable Functions, with proofs: https://microsoft.com/en-us/research/uploads/prod/2021/10/DF-Semantics-With-Proofs.pdf
* Ramalingam, Vaswani: https://microsoft.com/en-us/research/wp-content/uploads/2016/02/popl38-ramalingam.pdf
* Securing Asynchronous Exceptions: https://webspace.science.uu.nl/~4110161/pubs/asynch-mac.pdf
* Oxide RFD 397: https://rfd.shared.oxide.computer/rfd/397 ; RFD 400: https://rfd.shared.oxide.computer/rfd/400
* Smith: https://vorpus.org/blog/notes-on-structured-concurrency-or-go-statement-considered-harmful/
