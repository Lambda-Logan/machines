# Addendum to PRIOR-EFFECTS.md: the papers that were read only in part

Written 2026-11-20, after `PRIOR-EFFECTS.md` (not rewritten). Purpose: finish the partial readings
and settle the algebraic status of swap/commute, discard and copy, and whether each can be a
per-operation tag.

Marks: **[read]** the text itself today (PDF text extracted locally with `pdftotext`, or page HTML
fetched with `curl`); **[fetch]** only through a question-answering fetch tool; **[mine]** my
inference; **[recall]** memory. Nothing in this addendum is [fetch]: where the earlier report had
[fetch] and I could not reach the text, I say so and leave the claim unconfirmed.

## 0. Ledger: what was read, and how

"Line by line" means every line of the stated range. "Scanned" means: section headings, every
numbered statement, and every line matching commut / swap / idempot / discard / copy / parallel /
order, each read with its surrounding paragraph. Scanned is weaker than read in full.

| # | source | copy used | read line by line | scanned only | not read |
|---|---|---|---|---|---|
| 1 | Kammar, Plotkin, POPL 2012 | `prior-src/pdf/kp.pdf` (13 pp.); pages 8 to 12 re-extracted with `pdftotext -layout` because the two-column text of Figure 7 and Figure 8 was scrambled | sections 1 to 7, Figures 1 to 8, all of pages 1 to 12 | | reference list (p. 12 to 13) |
| 2 | Hyland, Plotkin, Power | `prior-src/pdf/hpp.pdf` (43 pp., 1,942 text lines; the earlier ledger said 1,763) | sections 1 to 7 and Appendix A | | reference list |
| 3 | Ahman, Pretnar, Asynchronous Effects (POPL 2021, arXiv 2003.02110v3) | `prior-src/pdf/aeff.d.txt` | sections 1, 2, 3.2, 4.3, all of 5 (5.1 to 5.5), 6 up to "Modal types" | 3.1, 3.3, 3.4, 4.1, 4.2, 4.4 (the earlier report read these line by line; I did not repeat it) | references |
| 3b | Ahman, Pretnar, Higher-Order Asynchronous Effects (LMCS 20(3), 2024, arXiv 2307.13795) | downloaded today | section 6.3 (remote calls and cancellation); section list | searched for timeout, cancel | everything else |
| 4 | Führmann, Direct models | **not reached.** `www.lfcs.inf.ed.ac.uk`, `publish.lfcs.inf.ed.ac.uk`, `era.ed.ac.uk`, `core.ac.uk`, `www.cs.bham.ac.uk`, `www.mscs.dal.ca` are refused by the session proxy (policy denial, not retried); sciencedirect is refused | nothing of the paper or the thesis | | all |
| 4' | restatements of Führmann's notions that I did read | Staton, Levy section 2.3 (cites Führmann's MFPS paper as [12]); Kammar, Plotkin section 4; nLab "thunk-force category" (HTML via `curl`) | those passages | | |
| 5 | Power, Robinson, Premonoidal categories | **not reached** (Cambridge refused; LFCS refused; no arXiv copy) | nothing of the paper | | all |
| 5' | restatements I did read | Staton, Levy section 8.1 (Definition 23, attributed to Power and Robinson); Román, "Promonads and string diagrams for effectful categories" (arXiv 2205.07664) Definitions 2.1, 2.2; nLab "premonoidal category" (HTML via `curl`); Carette et al. Def. 2.8 (earlier report) | those passages | | |
| 6 | Staton, Levy, POPL 2013 | `prior-src/pdf/pr.pdf` (the earlier agent's file name; it is this paper) | section 2 (2.1, 2.2, 2.3) and sections 8.1, 8.2 | sections 3 to 7, 8.3, 9 by keyword (central, commut, copyable, discardable) | the rest line by line |
| 7a | Xia et al., Interaction Trees | `prior-src/pdf/itrees.pdf` | section 3.1 end, start of 3.2, 5.2 end, 8.2 (algebraic effects), 9 (future work) | sections 4 to 8 | sections 4 to 7 line by line |
| 7b | Chappe et al., Choice Trees | `prior-src/pdf/ctrees.pdf` | the laws paragraph of section 4.2, section 5.1, 5.2 statements | sections 1 to 6: every numbered definition and lemma | sections 1 to 3, 6 line by line |
| 7c | Bahr, Hutton | `prior-src/pdf/bahr.pdf` | sections 3.1, 3.2, 6.1, the law paragraphs of 5, the `interp` law of 7.3, 8.1, 8.2 (start), 8.5 | 6.2, 8.3, 8.4 (calculations) | calculations line by line |
| 7d | Li, Weirich, Program Adverbs | `prior-src/pdf/adverbs.pdf` | end of 3.4, the "Dynamically" paragraph of 3.5, Figure 9, the Haxl cost paragraph of 5.1 | all sections by keyword | sections 1, 2, 4, 6, 7 line by line |
| 7e | Capriotti, Kaposi, Free Applicative Functors | `prior-src/pdf/freeap.pdf` | | all sections: every numbered statement; lines on order of effects | sections 2 to 10 line by line |
| 7f | Bauer, Pretnar, effect system | `prior-src/pdf/eff.pdf` | section 6 (6.1, 6.2), the state equations of 7.1 | sections 2 to 5: every numbered statement | sections 2 to 5 line by line |

Item 7 therefore remains "scanned", not "read from first page to last". I stopped there because
none of the scans turned up a statement on commute, discard or copy beyond those quoted below;
that is a negative found by search, and a search can miss.

## 1. Kammar and Plotkin [read, whole paper]

### 1.1 What the earlier reading (section 4 only) missed

* **Setting.** The language MAIL is call-by-push-value with one kind of computation per effect
  set ε; "effects" are literally the operation symbols (Definition 1: a pre-signature has a set of
  operation symbols and a set E of effect sets, subsets of it). A model assigns to each ε a theory
  `T_ε` whose signature contains the operations of ε, and to each inclusion `ε1 ⊆ ε2` a translation
  `T_{ε1⊆ε2}` (Definition 3). So every condition in Figure 7 is a condition on **the theory of an
  effect set**, never on a single operation in isolation.
* **Two ways to get `T_ε` from one big theory T.** Conservative restriction (Definition 8):
  `T|ε = ⟨ε, ≤ ∩ Terms_ε × Terms_ε⟩`, all consequences of T that mention only ε. Axiomatic
  restriction (Definition 11): the theory generated by those *axioms* of a chosen presentation that
  mention only ε. Theorem 9: validity in the conservative model is equivalent to validity of the
  erased programs (ground returner types only). Theorem 12: validity in the axiomatic model implies
  it (one direction). [mine] This matters for a tag: restricted axiomatically from the three usual
  global-state equations, `{lookup}` alone gets *no* equation (each of the three mentions `update`),
  so nothing is provable about it; the paper's example instead declares read-only regions with the
  separate theory `T_Env`.
* **Conjecture 10** (restriction commutes with sum and tensor under conditions left unspecified) is open; the
  Eckmann–Hilton argument shows `(Monoids ⊗ Monoids)|_{·,e}` is commutative while
  `Monoids|_{·,e} ⊗ Monoids|_∅` is not.
* **The theories used as examples**, with their axioms:
  * semilattices (signature `∨ : 2`): `x∨y = y∨x`, `(x∨y)∨z = x∨(y∨z)`, `x∨x = x`; lower adds
    `x ≤ x∨y`, upper adds `x ≥ x∨y`;
  * lifting `T_⊥`: `⊥ ≤ x`;
  * global state `T_GS(V)` (signature `lookup : V`, `update_v : 1`):
    `lookup(λv. update_v(x)) = x`; `update_v0(lookup(λv. x_v)) = update_v0(x_v0)`;
    `update_v1(update_v2(x)) = update_v2(x)`;
  * overwrite (write-only) `T_OW(V)`: `update_v1(update_v2 x) = update_v2 x`;
  * environment (read-only) `T_Env(V)` (signature `lookup : V`): `x = lookup(λv. x)`;
    `lookup(λv1. lookup(λv2. x_{v1,v2})) = lookup(λv. x_{v,v})`.
  * sum `T1 + T2`: both sets of axioms; tensor `T1 ⊗ T2`: plus, for every `f1 : A1`, `f2 : A2`,
    `f1(λa1. f2(λa2. x_{a1,a2})) = f2(λa2. f1(λa1. x_{a1,a2}))`.
* **Discard needs the annotation.** The utilitarian Discard is
  `coerce_{ε⊆ε'} M to x:A. N = N` for `Γ ⊢_ε M : F_ε A`, `Γ ⊢_ε' N : B`. The paper notes that the
  equation obtained by erasing effect annotations, `M to x. N = N`, is in general not valid, and
  gives a non-example at a thunk type to show why Theorems 9 and 12 are restricted to ground types.
* **Parallelism is future work**: the last sentence of the further-work section lists accounting
  for parallelism as not done.

### 1.2 Figure 7, exactly

Each row: name; pristine form; abstract side condition; algebraic equivalent; example theories.
The text says that in a row all conditions are equivalent in any MAIL model, the first column
being quantified over all `ε' ⊇ ε`. `δ` is the diagonal, `L` the functor action, `str`, `str'` the
strengths, `ψ = μ∘L str'∘str`, `ψ̃ = μ∘L str∘str'` (the text writes θ for μ at that point).

| name | pristine form | abstract condition | algebraic equivalent | examples listed |
|---|---|---|---|---|
| Discard | `M to x. return ⋆ = return ⋆` | `T_ε` **affine**: `η_1 : 1 → |F_ε 1|` has a continuous inverse | for all ε-terms t: `t(x,…,x) = x` | read-only state; convex, upper and lower semilattices |
| Copy | `M to x. M to y. return (x,y) = M to x. return (x,x)` | `T_ε` **relevant**: `ψ ∘ δ = L δ` | for all ε-terms t: `t(t(x11,…,x1n),…,t(xn1,…,xnn)) = t(x11,…,xnn)` | exceptions, lifting, read-only state, write-only state |
| Weak Copy | `M to x. M = M` | `μ ∘ str ∘ δ = id` (as printed) | for all ε-terms t: `t(t(x1,…,xn),…,t(x1,…,xn)) = t(x1,…,xn)` | any affine or relevant theory: lifting, exceptions, read-only and write-only state, all three semilattice theories |
| Swap | `M1 to x1. M2 to x2. return (x1,x2) = M2 to x2. M1 to x1. return (x1,x2)` (with coercions to ε) | `T_{ε1⊆ε}`, `T_{ε2⊆ε}` **commute**: `ψ∘(m^{ε1⊆ε} × m^{ε2⊆ε}) = ψ̃∘(m^{ε1⊆ε} × m^{ε2⊆ε})` | `T_{ε1⊆ε}` translations commute with `T_{ε2⊆ε}` translations (the tensor equations) | `T1 → T1 ⊗ T2 ← T2`, e.g. distinct global memory cells |
| Weak Swap | as Swap with `return x1` | Swap's condition precomposed with `id × η_1^{ε2}` | for all `t = T1(t')`, `s = T2(s')`: `t(s(x1,…,x1),…,s(xn,…,xn)) = s(t(x1,…,xn),…,t(x1,…,xn))` | the case where `T_ε2` is affine, e.g. read-only state and the three semilattices |
| Isolated Swap | as Swap with `return ⋆` | Swap's condition precomposed with `η_1^{ε1} × η_1^{ε2}` | `t(s(x,…,x),…,s(x,…,x)) = s(t(x,…,x),…,t(x,…,x))` | the case where `T_ε1` is affine: the same examples |
| Unique | `M1 = M2` for `M_i : F_ε 0` | `F_ε 0 = 0, 1` | `T_ε` equates all ε-constants | all three state theories, all three semilattice theories, a single unparameterised exception, lifting |
| Pure Hoist | `return thunk M = M to x. return thunk return x` | `L η_W = η_{|F_ε W|}` | all ε-terms are equal to variables | the empty theory, inconsistent theories |
| Hoist | `M to x. return thunk (x, thunk M) = M to x. return thunk (x, thunk return x)` (as printed, up to bracketing) | `⟨L η, id⟩ = str ∘ δ` (as printed) | every ε-term is a variable or independent of its variables | theories with only constants: lifting and exceptions |

Stated after the figure: each of the Discard and Copy conditions implies Weak Copy's; Swap's
implies Weak Swap's, which implies Isolated Swap's. Weak Copy, Weak Swap and Isolated Swap are
said to be new.

### 1.3 Theorem 13, exactly, and its companions

**Theorem 13.** For each of Discard, Pure Hoist and Hoist, the algebraic condition holds for a
theory T iff for all operations `f : A` it holds for the term `t = f(λa. x_a)`. For each of the
various Swap optimisations, the algebraic condition holds for `T1 → T ← T2` iff for each
`f1 : A1` in Σ1 and `f2 : A2` in Σ2 it holds for `t = f1(λa1. x_a1)` and `s = f2(λa2. x_a2)`.
Proof: induction over terms (one sentence).

**The exceptions are Copy, Weak Copy and Unique.** Counterexample given: in `T_GS(2)` both `lookup`
and `update` are idempotent, but the term `lookup(λa. update_0 x_a)` is not. [mine, unfolding it]
The term reads a, then writes 0, then continues with `x_a`. Twice: read a, write 0, read 0,
write 0, continue with `x_{a,0}`. Once with the result duplicated: `x_{a,a}`. They differ when
a ≠ 0. *Why* Copy fails operation-wise: the Copy equation substitutes t into itself, and for a
composite `t = f(g)` the copy `f(g(f(g(…))))` puts g between two f's; collapsing the two f's
requires moving g out of the way, i.e. f and g must commute. Discard's equation `t(x,…,x) = x`
never interleaves two operations, so it passes through composition; Swap's is checked on pairs
because substituting only ever needs "this f past that g".

The paper adds that Copy is established in practice by equational reasoning on normal forms:
write-only state is relevant because every term rewrites to a single `update_v x`.

**Corollary 14.** Discard, Pure Hoist, Hoist pass to sums `T1 + T2`; the Swap conditions pass to
sums when all four pairs satisfy them.
**Proposition 15.** Every condition of Figure 7 is inherited by a theory with the same signature
and more (in)equations.
**Theorem 16.** Let T, T' be relevant. If all operations of Σ have arity 0, `T + T'` is relevant;
if all have arity 1, `T ⊗ T'` is relevant; if T is also affine, `T ⊗ T'` is relevant. The same
with Weak Copy's condition.
**Proposition 17.** If every nullary operation commutes with every operation, Unique's condition
holds.

### 1.4 The worked example (section 5), which the earlier reading skipped

Regions are partitioned into read-only, write-only, read-write. The theory is
`Th{raise,throw}∅ + ((⊗ T_Env) ⊗ (⊗ T_OW) ⊗ (⊗ T_GS) ⊗ (Th{rollback,abort}∅ + Th{input}∅ + Th{output}∅ + (T_ND ⊗ T_Ω)))`.

* `ζ^Discard = {∨, lookup^ρ | ρ readable}`; `ζ^{Pure Hoist} = ∅`;
  `ζ^Hoist = {raise, throw, abort, rollback, Ω}`. Proposition 18: if `ε ⊆ ζ^o` then o is valid for
  `T_ε`. **So Discard is assigned per operation, and the operations that have it are exactly the
  reads and nondeterministic choice.**
* Figure 8 gives, for each operation, the set of operations it Swaps, Weak-Swaps, Isolated-Swaps
  with. Rows that matter here:
  * `lookup^ρ0`: Swap with Ω, input, output, raise, throw, abort, rollback, **every `lookup^ρ`
    (the same region included)**, `update^ρ` for ρ ≠ ρ0, ∨; Isolated Swap only with `update^ρ0`.
  * `update^ρ0`: Swap with Ω, input, output, rollback, abort, `lookup^ρ` and `update^ρ` for
    ρ ≠ ρ0, ∨; Weak Swap with `lookup^ρ0`; nothing with `raise`, `throw`, `update^ρ0`.
  * `∨`: Swap with Ω, raise, throw, rollback, abort, every lookup and update, ∨.
  * `raise`: Swap with lookup, `raise`, ∨. `throw` (parameterised): not with `throw`.
  Proposition 19: if `ε2 ⊆ ⋂_{op∈ε1} ζ^o(op)` then o is valid for `T_ε1 → T_{ε1∪ε2} ← T_ε2`. The
  paper remarks that 200 pairs were checked instead of 2^20 pairs of effect sets.
* **Theorem 20 (Copy), as printed:** if `input, update, ∨ ∉ ε` and for every read-write region ρ,
  `{lookup^ρ, update^ρ} ⊄ ε`, then `T_ε` validates Copy. [mine] "update" there is almost certainly
  a misprint for "output": the explanation that follows keeps `T_OW` and the per-region clause
  would otherwise be redundant. Either way the shape is the point: **Copy is a condition on the
  set ε (no region both read and written), not a list of good operations.**
* **Theorem 21 (Weak Copy):** the same without the exclusion of ∨, excluding input and output.
* **Theorem 22 (Unique).**

### 1.5 Which theory has which property (collected from Figure 7, Figure 8, section 4 text)

| theory | affine (Discard) | relevant (Copy) | commutative with itself (Swap, ε1 = ε2) | source |
|---|---|---|---|---|
| read-only state `T_Env` | yes | yes | yes (`lookup` Swaps with `lookup`) | Fig. 7 examples; Fig. 8 |
| write-only state `T_OW` | not listed; [mine] no, `update_v(x) ≠ x` | yes | no (`update^ρ0` is outside every swap set of `update^ρ0`) | Fig. 7; text after Thm 13; Fig. 8 |
| global state `T_GS` | no as a theory (`lookup` alone is in `ζ^Discard`) | no (the counterexample) | no | Thm 13 text; Fig. 8 |
| semilattices (nondeterminism) | yes | **not listed under Copy; only under Weak Copy.** [mine] not relevant: `(x11∨x12)∨(x21∨x22) ≠ x11∨x22` | yes (stated on p. 10: for them the identity translations commute) | Fig. 7; p. 10 |
| lifting `T_Ω` | no | yes | yes (Ω Swaps with Ω) | Fig. 7; Fig. 8 |
| exceptions | no | yes | one unparameterised exception: yes (`raise` with `raise`); several: no (`throw`) | Fig. 7; Fig. 8 |
| input, output (free theories) | no | no (Thm 20 excludes them) | no | Thm 20, 21; Fig. 8 |
| empty theory | all | all | all | Pure Hoist row |

## 2. Hyland, Plotkin, Power [read, whole paper]

* **Definition 5, exactly.** Given countable Lawvere theories L, L', the tensor `L ⊗ L'` is defined
  by the universal property of having maps of theories from L and L' to it, with commutativity of
  all operations of L with respect to all operations of L': for `f : a → b` in L and
  `f' : a' → b'` in L', the square `(f × b') ∘ (a × f') = (b × f') ∘ (f × a')` commutes. In
  equations: for binary f and ternary g,
  `f(g(x11,x12,x13), g(x21,x22,x23)) = g(f(x11,x21), f(x12,x22), f(x13,x23))`.
* **Theorem 8, exactly.** For any category C with countable products there is a coherent
  equivalence of categories between `Mod(L ⊗ L', C)` and `Mod(L, Mod(L', C))`. (Enriched form:
  Definition 6, Theorem 9; the 2-categorical ground is Appendix A: `T_cp` has a unique symmetric
  pseudo-commutativity, Theorems 15 and 16.) In words [mine]: a model of the tensor is an
  L-algebra whose operations are L'-homomorphisms.
* **What the earlier reading missed.**
  1. *The sum* (section 3): Theorem 3 (theories are cocomplete); Proposition 1 and Theorem 4
     (`Σ* + T` is `T(ΣT)*`); Corollary 2 (it is also `μz. T(Σz + −)`, the generalised resumptions
     transformer); Corollary 3 (`(− + E) + T = T(− + E)`); Theorem 5
     (`Mod*(L + L', C) ≃ Mod*(L, Mod*(L', C))`). The paper notes the coprojections into a sum need
     not be faithful.
  2. *More tensors* (section 5): Corollary 6 (state for `S = V^L` is the L-fold tensor of
     one-cell state: **distinct cells commute by definition of the tensor**); state ⊗ lifting
     gives `update_{l,v}(Ω) = Ω`; nondeterminism with lifting: the tensor only adds `Ω ∨ Ω = Ω`,
     already an instance of idempotency, so sum and tensor coincide; Theorem 12
     (`T_L(M ⊗ −)` is the monad of `L_M ⊗ L`, for a monoid M: the "complexity" or writer monad);
     Corollary 7.
  3. *Operation transformers* (section 6): Theorem 13 (algebraic operations of T correspond to
     maps of `L_T`), Proposition 4 (operation transformers are monad maps). The handler of
     exceptions is not algebraic.
  4. *Pairwise combination* (section 7): the proposed overall formula
     `L_E + (L_S ⊗ (L_I/O + (L_N ⊗ L_Ω)))`; "graphical combinations": a finite undirected
     **irreflexive** graph whose nodes are theories, operations of two nodes commuting iff the
     nodes are adjacent; every `+`/`⊗` polynomial is such a graph, not conversely (the four-node
     path); Proposition 5, Theorem 14, Corollary 8. The paper's stated advantage: one only has to
     decide the pairwise relationships.
* **Tensor of a theory with itself; commutativity of one theory.** The paper has no definition of
  "commutative theory". Its graphs are irreflexive, so "does a theory commute with itself" is not
  expressible in a graphical combination. What it says about combining a theory with a copy of its own kind (section 7):
  `L_E ⊗ L_E'` is the theory of a single constant with no equations (unless E or E' is empty);
  `L_S ⊗ L_S' = L_{S×S'}`; **`L_N ⊗ L_N = L_N`**; `L_I/O ⊗ L_I'/O'` has no known interpretation;
  `L_I ⊗ L_O` gives `T_I(O* × −)`. [mine] `L ⊗ L'` always takes two *copies*; `L_E ⊗ L_E'`
  collapsing two different exceptions into one constant is the Eckmann–Hilton effect. A theory L
  "commutes with itself" when the two identity maps `L → L ← L` satisfy Definition 5's square,
  i.e. when the codiagonal `L + L → L` factors through `L ⊗ L`. That phrasing is Kammar and
  Plotkin's (p. 10), not this paper's.
* **Concurrency.** The only mention: `L_I/O ⊗ L_N` is said to hint at a trace model, and the paper says a
  Milner-style parallel operator would fail there because it is sensitive to the order of
  communication and choice. No parallel execution is defined.

## 3. Ahman and Pretnar, AEff [read: sections 1, 2, 3.2, 4.3, 5, 6]

Section 5 of the POPL paper has five subsections. **None is a timeout example** (the word occurs
only for Koka's `setTimeout`, in related work); the brief's list is wrong on that point. They are:

1. **5.1 Guarded interrupt handlers.** `promise (op x when guard ↦ comp) as p in cont` is sugar
   for a recursive handler `waitForGuard` that reinstalls itself until the guard holds. Typing
   needs a least fixed point of the handler annotation, and part of the encoding shows in the type.
   Every interrupt is still propagated into `cont` whether or not the guard holds. No guarantee
   beyond typing.
2. **5.2 Preemptive multi-threading.** Interrupts `stop`, `go` (from a timer process run in
   parallel). `waitForStop` installs a handler for `stop` whose body installs a handler for `go`
   and then **awaits** its promise; because handlers propagate outwards over the continuation
   (algebraicity), the await blocks the whole remaining computation until `go` arrives; then
   `waitForStop` is reinstalled. Usage: `waitForStop (); comp`, with `comp` unaware. Several
   threads: thread ids in payloads and guarded handlers. Not guaranteed: fairness, that the timer
   exists, anything about when `stop` lands.
3. **5.3 Remote function calls.** `callWith x`: take a fresh `callNo` from a counter, signal
   `call (x, callNo)`, install a guarded handler for `result (y, callNo')` with matching number,
   return a thunk that awaits the promise. Callee: a recursive handler for `call` that runs `f x`,
   signals `result (y, callNo)`, reinstalls itself. **Cancellation**: `awaitCancel callNo k`
   installs a guarded handler for `cancel callNo`, whose body installs a handler for a `dummy`
   interrupt and awaits it, so the continuation (the running `f x`) stalls forever. Left as is,
   this stalls every unfinished call, since they share one continuation; an auxiliary reinvoker
   process (omitted in the paper) reissues the other calls. Stated limits: the cancelled
   computation is stalled, not discarded (a memory leak). Not stated, hence not guaranteed
   [mine]: what happens to effects the cancelled `f x` already performed (signals already issued
   stay issued); that the caller's promise is ever fulfilled (awaiting it blocks forever); any
   equation relating a cancelled call to no call. **There is no notion of an operation that is
   safe to cancel.** The journal version (section 6.3 [read]) sends the task itself as a boxed
   function, spawns one process per call so that `cancel` stalls only that process (no reinvoker),
   awaits an `impossible : 0` interrupt, and repeats that the cancelled computation is stalled and
   leaks.
4. **5.4 Runners of algebraic effects.** A runner (co-operations `A_op → R ⇒ B_op × R`) becomes a
   separate process: a recursive handler for `opReq (payload, callNo)` that computes the answer
   from its resource, signals `opRes (answer, callNo)`, and reinstalls itself with the new
   resource. Examples: a linear-congruential random generator (resource = seed) and a heap with
   `alloc`, `lookup`, `update` in one request/response pair. Client: `random ()` signals, installs
   a guarded handler, **awaits at once**. [mine] So each client call is blocking, and the runner
   serves requests in interrupt-arrival order; with two clients the heap's answers depend on that
   order. Nothing is proved; initialisation and finalisation are omitted.
5. **5.5 Non-blocking post-processing.** `process_op p with (⟨x⟩ ↦ comp) as q in cont` is sugar
   for `promise (op _ ↦ await p until ⟨x⟩ in let y = comp in return ⟨y⟩) as q in cont`: a second
   handler for the same `op`, whose await can fire because the earlier handler has by then
   fulfilled p. Chains run "in their program order", the paper says, because interrupts act like deep handling.
   That is an argument in prose, not a theorem.

Also read: section 3.2 gives two sources of **non-confluence** (reduction under a handler versus
triggering it; a signal moving out past a handler versus an interrupt moving in, which yields the
two orders `↑op' ↑op''` and `↑op'' ↑op'`). Section 6: in `P || Q`, Q receives interrupts in the
order P issued the signals (a remark; the paper says the ordering could be relaxed).

## 4. Führmann: not confirmed

I could not obtain "Direct models of the computational lambda-calculus" or the thesis. The numbers
"Def. 15, Def. 20, Prop. 44" in `PRIOR-EFFECTS.md` therefore stay **[fetch], unconfirmed**; I can
neither confirm nor correct them. What I can give instead, read today:

* **Staton and Levy section 2.3**, citing Führmann's paper for the notions: in a cartesian
  premulticategory, `t : Δ → A` is **discardable** if for all `u : (Γ, Γ') → B`,
  `t ↝ x. (u[wk_x]) ≡ u[wk_Δ]`; and **copyable** if for all `u : (Γ, y:A, z:A, Γ') → B`,
  `t ↝ x. (u[ctrct^{y,z}_x]) ≡ (t ↝ y. t ↝ z. u)[ctrct^{Δ,Δ}_Δ]`. Definition 4: a cartesian
  multicategory is a cartesian premulticategory in which every morphism is central, discardable
  and copyable.
* **Kammar and Plotkin section 4**: the Discard, Copy and Swap rows are marked as having been
  considered by Führmann for a fixed monad, including the equivalence of the two program forms
  with the abstract condition; affine and relevant are credited to Kock and Jacobs as well. They
  cite the thesis and "Varieties of effects", not the MFPS paper.
* **nLab, thunk-force category**: a morphism f is **thunkable** if `(L f) θ = θ f`; in the Kleisli
  category of the maybe monad the thunkable morphisms are the total functions. [recall] In
  Führmann, thunkable implies central, copyable and discardable; I did not read that today.

## 5. Power and Robinson: read only as restated

* **Binoidal category** (Staton, Levy 8.1.3, attributed to Power and Robinson; Román Def. 2.1):
  a category with `⊙` functorial in each argument separately. For `f : A → B`, `g : C → D` there
  are two composites `A ⊙ C → B ⊙ D`: `(B ⊙ g) ∘ (f ⊙ C)` and `(f ⊙ D) ∘ (A ⊙ g)`. If they are
  equal, f and g **commute**. A morphism is **central** if it commutes with all morphisms (Román
  and nLab require both the left and the right square).
* **Premonoidal category** (Staton, Levy Definition 23, attributed to Power and Robinson): a
  binoidal category with an object i and **central** natural isomorphisms `λ : i ⊙ y ≅ y`,
  `ρ : x ⊙ i ≅ x`, `α : (x ⊙ y) ⊙ z ≅ x ⊙ (y ⊙ z)` satisfying the triangle and pentagon laws.
  Strict: a monoid in the multicategory of categories and separately-functorial maps.
* **Centre**: the wide subcategory `Z(C)` of central morphisms; it is monoidal (Román section 2.1;
  nLab). A monoidal category is a premonoidal category in which all morphisms are central
  (Staton, Levy 8.3).
* Staton and Levy Propositions 28, 29: central in a premulticategory iff central in the induced
  binoidal/premonoidal category. Theorem 26: premulticategories with tensors and premonoidal
  categories (on a fixed set of objects) are equivalent data.

## 6. Staton and Levy [read: sections 2, 8.1, 8.2]

* "t commutes with u" and "central": as quoted in `PRIOR-EFFECTS.md`; confirmed word for word.
  It is a **binary relation between two morphisms** first, and central is its universal closure.
* **State.** The only characterisation given is of central morphisms in the premulticategory of
  stateful functions `(ΠΓ) × S → A × S`: they are those with `t(a, s) = (t1(a), s)`. The paper does
  **not** say which stateful functions are copyable or discardable (searched the whole text).
  [mine] From the two definitions in section 2.3: discardable iff the state is unchanged,
  `t(a,s) = (t1(a,s), s)` (reads allowed); copyable iff running twice equals running once and
  duplicating, which holds for reads and for constant writes. This agrees with Kammar and
  Plotkin's examples (read-only: affine and relevant; write-only: relevant only).
* Monoid example: a monoid M gives a one-object premulticategory and the monad `M × (−)`; the
  three notions of commutativity (monoid, monad, premulticategory) coincide. [mine] This is the
  source's version of the Agda `Hit` counter: for a commutative M every morphism is central, yet
  nothing but the unit is discardable or copyable.

## 7. The rest (scanned; see ledger)

* **Interaction Trees.** Sections 4 to 8 contain no statement about commuting, discarding or
  copying effects. The one relevant law remains section 3.1's
  `interp_state (x ← get;; y ← get;; k x y) s ≈ interp_state (x ← get;; k x x) s`, and section 8.2
  says that such equations are proved *relative to an interpretation of the events* rather than
  postulated on the signature. Section 9 names nondeterminism and concurrency as future work.
* **Choice Trees.** Section 4.2: delayed branching is associative, commutative, idempotent up to
  strong bisimilarity; stepping branching is commutative and idempotent only up to an extra
  `Step`, and not associative. That is the semilattice theory for the *choice* effect, not a
  statement about external events. Lemma 5.1: `interp h` preserves `~` only for simple handlers;
  Lemma 5.2: `refine_cst h t ≲ t`, `refine_state h t s ≲ t`. No commutation hypothesis on
  handlers appears, and no theorem equates a scheduled run with a sequential one.
* **Bahr and Hutton.** Section 3: `Fork x` is `eval x ∥⃗ return 0`; on plain trees this is too
  synchronous (`Add (Fork x) y` evaluates y only after x), which motivates codensity trees.
  Section 6: the compiler specification is `do v ← eval e; exec c (v : s) ≅ exec (comp e c) s`.
  Section 5: `⊕` with `Zero` is an idempotent commutative monoid; commutativity of `∥⃗` applies
  only to left arguments, whose results are discarded. Section 8: channels with a `Concurrent`
  instance (`SendInt c n ⇄ ReceiveInt c` gives `Later (return ((), n))`, else `Zero`), handled by
  `interpSt`; after handling only τ steps remain. Nothing relates `∥` to sequencing under a
  commutation assumption.
* **Program Adverbs.** Besides what the earlier report has: section 3.5 explains why there is no
  parallel variant of the monadic adverb: commutative monads are commutative because their
  particular effects commute, and no general transformer makes an arbitrary monad commutative.
  In the Haxl case study the `liftA2` of the cost model is commutative, which is why that
  interpretation needs no power-set transformer. Both remarks say the same thing as the design:
  commutation is a property of the effects, to be assumed or proved per effect.
* **Free Applicative Functors.** Propositions 1 to 4 and Lemmas 1 to 8 are about the free
  construction (isomorphism of the two definitions, applicative laws, functoriality, adjunction,
  existence by accessibility). No statement about commuting, discarding or copying effects; the
  order of effects is left to the interpreter.
* **Bauer and Pretnar.** Sections 2 to 5 are syntax, typing, safety (Theorem 4.1, Corollary 4.2),
  skeletal types (4.4), denotational semantics (5.1 coherence, 5.2 induction principle, 5.4
  soundness, 5.8 adequacy). Section 6: denotational equality implies contextual equivalence
  (6.1); β and η rules; the induction principle for effects. No general discard, copy or swap law
  is stated in 2 to 6. The state equations come in 7.1, under the state handler H:
  `H[lookup(y. update y (_. c)), e] ≡ H[c, e]`;
  `H[lookup(y. lookup(z. c)), e] ≡ H[lookup(y. c[y/z]), e]`;
  `H[update e (_. update e' (_. c)), e] ≡ H[update e' (_. c), e]`;
  `H[update e (_. lookup(y. c)), e] ≡ H[update e (_. c[e/y]), e]`;
  and three commutation equations for `ι1 ≠ ι2`.

## 8. Corrections to PRIOR-EFFECTS.md

1. **Section 8 table, Copy row: the semilattices are not examples of Copy.** Figure 7 lists
   exceptions, lifting, read-only state, write-only state. The three semilattice theories appear
   under *Weak Copy* (`M to x. M = M`), and under Discard. Nondeterministic choice is discardable
   and commutative but not copyable.
2. **Theorem 13's exceptions are three, not one**: Copy, Weak Copy and Unique.
3. **Discard is not only "per operation by Theorem 13"; it is a condition on `T_ε`, and the erased
   equation is invalid in general.** The tag is sound only when the discarded computation's whole
   effect set consists of discardable operations.
4. **"equivalently the HPP equation between two operations of one theory" (section 8, first
   bullet) over-reads HPP.** Definition 5 relates two theories; HPP never defines a theory
   commuting with itself and uses irreflexive graphs. The single-theory notion is Kammar and
   Plotkin's (identity translations commute; Swap with `ε1 = ε2`) and Carette et al.'s commutant.
5. **Führmann's Def. 15, Def. 20, Prop. 44 remain unconfirmed.** Cite Staton and Levy section 2.3
   for discardable and copyable instead, which was read.
6. **Staton and Levy do not give "central, copyable, discardable" for state**, only central. The
   earlier text did not claim otherwise, but answer (b) leans on Führmann for the other two; the
   state facts for discard and copy come from Kammar and Plotkin's examples.
7. **Ledger slips.** `hpp.txt` has 1,942 lines including Appendix A, not 1,763. The file
   `prior-src/pdf/pr.pdf` is Staton and Levy, not Power and Robinson.
8. **AEff has no timeout example** (a point of the brief, not of the earlier report). Its
   cancellation is by stalling in both the POPL and the journal version.
9. **Kammar and Plotkin, parallelism.** The paper lists parallelism as future work. So the earlier
   answer (c) stands, with the paper's own statement added.
10. **Theorem 20 as printed excludes `update`**, which contradicts the paper's own explanation;
    quote it with that caveat.

## 9. Direct answers

### (1) Exact definitions

* **Commute (two computations or two operations).**
  Staton and Levy section 2.1: `t : Γ1 → A` commutes with `u : Γ2 → B` if for all v,
  `t ↝ x. u ↝ y. v ≡ u ↝ y. t ↝ x. v` (both orders of x, y in v's context).
  Binoidal form (Power and Robinson as restated in Staton and Levy 8.1.3):
  `(B ⊙ g) ∘ (f ⊙ C) = (f ⊙ D) ∘ (A ⊙ g)`.
  Algebraic form for operations `f1 : A1`, `f2 : A2` (Kammar and Plotkin section 3.2; Hyland,
  Plotkin, Power Definition 5):
  `f1(λa1. f2(λa2. x_{a1,a2})) = f2(λa2. f1(λa1. x_{a1,a2}))`.
  For effect sets (Kammar and Plotkin Figure 7, Swap): the translations `T_{ε1⊆ε}`, `T_{ε2⊆ε}`
  commute, `ψ∘(m1 × m2) = ψ̃∘(m1 × m2)`. **Central** = commutes with everything (Staton and Levy
  2.1). **Commutative theory** = Swap with `ε1 = ε2` (Kammar and Plotkin p. 10).
* **Discardable.** Morphism: `t ↝ x. (u[wk_x]) ≡ u[wk_Δ]` for all u (Staton and Levy section 2.3).
  Theory: **affine**, `η_1 : 1 → |F_ε 1|` invertible; algebraically `t(x,…,x) = x` for all terms
  (Kammar and Plotkin Figure 7, Discard). Program form: `M to x. return ⋆ = return ⋆`.
* **Copyable.** Morphism: `t ↝ x. (u[ctrct^{y,z}_x]) ≡ (t ↝ y. t ↝ z. u)[ctrct]` (Staton and Levy
  section 2.3). Theory: **relevant**, `ψ ∘ δ = L δ`; algebraically
  `t(t(x11,…,x1n),…,t(xn1,…,xnn)) = t(x11,…,xnn)` for all terms (Figure 7, Copy). Program form:
  `M to x. M to y. return (x,y) = M to x. return (x,x)`.

### (2) Which can be a per-operation tag

* **Discard: per operation.** Theorem 13: the theory is affine iff every operation f satisfies
  `f(x,…,x) = x`. Used as such in the paper (`ζ^Discard`, Proposition 18).
* **Swap: per pair of operations.** Theorem 13, second half; Proposition 19; Figure 8. Not a
  unary tag in general: it is a relation. A unary tag `query` is the special case "the relation
  holds on the whole set Q × Q", which Theorem 13 reduces to checking generators pairwise.
* **Copy: not per operation.** Theorem 13 excludes it; counterexample
  `lookup(λa. update_0 x_a)` in `T_GS(2)`, built from two operations each idempotent.
* **For a "safe to cache" tag** [mine, from the above]. A cache does more than Copy: it replaces
  `x ← r; K; y ← r; N` by `x ← r; K; N[x/y]` for whatever K ran in between. That needs
  (i) r idempotent as a single operation, `r(λa. r(λb. x_{a,b})) = r(λa. x_{a,a})`, which *is* a
  per-operation equation, and (ii) r commutes with every operation that can occur in K, which is
  the pairwise Swap relation. Kammar and Plotkin's counterexample is exactly (i) without (ii).
  So a unary tag "cacheable" is unsound on its own. Sound designs: (a) cache only operations that
  are idempotent and lie in a set whose members pairwise commute, and empty the cache at every
  operation outside that set (the command barrier); or (b) declare the relation, as Figure 8
  does. Supporting fact [mine, short proof, not in any source]: if all operations of a set are
  idempotent and pairwise commute (each with itself too), every term over them is idempotent:
  for `t = f(λa. g_a(…))`, commute the inner f outwards past `g_a`, collapse `f f` by idempotency,
  then collapse `g_a g_a`. Hence "queries pairwise commute **and** each query is idempotent" makes
  the query theory relevant, and a cache confined between barriers is sound. Theorem 16's third
  clause (affine and relevant tensors stay relevant) is the published neighbour of this.
  The Agda result "a cache is sound only for a world that is a function of the request" is the
  degenerate case: the world's theory is `T_Env`-like, affine, relevant and commutative.

### (3) Global state

| operations in ε | discard | copy | commute with itself | where |
|---|---|---|---|---|
| `lookup` only (read-only, `T_Env`) | yes | yes | yes | Fig. 7 examples for Discard, Copy; Fig. 8 lookup row; Bauer, Pretnar 7.1 second equation; ITrees 3.1 |
| `update` only (write-only, `T_OW`) | no [mine: `update_v(x) ≠ x`; absent from `ζ^Discard`] | yes | no | Fig. 7 Copy examples; text after Thm 13; Fig. 8 update row |
| both on one cell (`T_GS`) | no | no | no | Thm 13 counterexample; Thm 20 |
| `lookup` and `update` on different cells | as their parts | as their parts (Thm 16, 20) | lookup/update of different cells Swap | Fig. 7 Swap example; Fig. 8; HPP Corollary 6; Bauer, Pretnar 7.1 |
| same cell, `update` then unused `lookup` | | | Weak Swap only | Fig. 8 |

Central, for comparison: only `t(a,s) = (t1(a), s)` (Staton and Levy 2.2): a read is not central.

### (4) Does "pairwise commuting" imply discardable or copyable?

No, and neither converse holds. From the sources:

| | commuting | discardable | copyable | source |
|---|---|---|---|---|
| read-only state | yes | yes | yes | KP Fig. 7, 8 |
| nondeterministic choice (semilattice) | yes | yes | **no** | KP Fig. 7 (Discard and Weak Copy only), p. 10 |
| lifting; one exception | yes | **no** | yes | KP Fig. 7, 8 |
| commutative-monoid writer (a counter) | yes (every morphism central) | **no** | **no** | Staton, Levy 2.2 (monoid example); HPP Thm 12; discard/copy failure is [mine] and is `Cancel.QueryNotEnough` |
| write-only state | **no** | no | yes | KP Fig. 7, 8 |
| global state; input; output | no | no | no | KP |

So the design's three tags are three independent axes. `query` (pairwise commuting) licenses
reordering and concurrent execution only. Cancellation needs discardable in addition. Caching
needs idempotent in addition (and commutation with everything up to the next barrier). The
read-only world is the corner where all three hold, which is why Haxl can get away with one
blanket assumption.

### (5) A concurrent execution proved equal to sequential under commutation?

No source does this. Read today, in full or by scan: Kammar and Plotkin prove sequential Swap and
name parallelism as future work; Hyland, Plotkin, Power define no execution; Staton and Levy and
the premonoidal literature give the interchange law, which is the static form of the statement
but has no schedules; AEff's semantics is nondeterministic and non-confluent, with type safety
only; choice trees and Bahr and Hutton keep every interleaving in the tree; Program Adverbs
validates commutativity by a set of both orders; Bauer and Pretnar prove a sequential swap for
distinct references and remark that it allows running in parallel, without defining that.
`Plans.exec-is-seq` remains without a published counterpart in this set; its hypothesis is
Kammar and Plotkin's Swap condition on Q × Q, and Theorem 13 is the published reason that
checking it on pairs of query operations suffices.

## 10. Still unread, and why

* **Führmann**, paper and thesis: every host that carries them is refused by the proxy or is on
  the refused list. Def./Prop. numbers unconfirmed.
* **Power and Robinson**: same. Definitions taken from three restatements that agree.
* **Jacobs, "Semantics of weakening and contraction"; Kock**: the origin of affine and relevant
  monads; not sought (Annals of Pure and Applied Logic is on sciencedirect).
* **Item 7 papers**: scanned, not read line by line (ledger). Interaction Trees sections 4 to 7,
  Choice Trees sections 1 to 3 and 6, Program Adverbs sections 1, 2, 4, 6, 7, free applicatives
  sections 2 to 10, Bauer and Pretnar sections 2 to 5.
* **AEff** sections 3.1, 3.3, 3.4, 4.1, 4.2, 4.4 were not re-read (the earlier report read them);
  the journal version was read only in section 6.3.
* **Staton and Levy** sections 3 to 7, 8.3, 9: keyword search only.
* No reference lists were read. No proof assistant development was compiled.
