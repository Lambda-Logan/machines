{-# OPTIONS --without-K --safe #-}

-- WHAT THE FINITENESS TABLES MEAN: a small semantic model of runs, against which every
-- relation table of `execution.rs` is checked for soundness (no run it misses) and
-- exactness (no atom it adds).
--
-- A run is what one reading of a stream does: `done n` (n items, then `None`), `stuck n`
-- (n items, then a call that never returns), `endless` (an item at every call). Its atom is
-- ends / stalls / never. The item VALUES are left out: no adapter's finiteness depends on
-- them except through which items pass a filter or where a stop falls, and those are
-- quantified over (every predicate, every stop point). Counts are kept where they decide
-- the atom (take, zip, chain).
--
-- Two readings of a claim P about a run r:
--   literal       atom r ∈ P.
--   convention    atom r ∈ P, or r is endless and P has `stalls` (`r ⊨C P`): what
--                 `execution.rs` says it does for a source it cannot see and for a stop
--                 that may not come ("counted as a stall").
--
--   take-sound/exact, filter-sound/exact, cycle-sound/exact, keep-sound/exact
--                    `Taking`, `Filtering`, `Cycling`, `Keeping` are EXACT, literally.
--   stopLit-sound/exact   a machine that may `Break` (one yield per item) has the relation
--                    {ends} {ends, stalls} {ends, NEVER}.
--   stopping-unsound      `Stopping`'s row for an endless input is {ends, stalls}: a stop
--                    that never comes leaves an endless run, which it misses (literal).
--   stopping-soundC, soundC-image   ... but under the convention every table is sound, and
--                    sound images compose (each table's stall row covers its never row).
--   ends-vacuousC    ... and under the convention the need `Ends` = {ends, stalls} covers
--                    EVERY run: its refusal of `Endless` refuses a claim, not a behaviour.
--   fold-bound, fold-bound-weakest   a fold (machine, then a reader to the end) asks the
--                    input the machine's need and `Ends` pulled back; sound for any sound
--                    relation, and the weakest such bound for an exact one.
--   try-fold-*       through the literal stop, `try_fold` over a stream that never ends is
--                    refused; through Rust's `Stopping` it is accepted, and a state that
--                    never refuses never returns.
--   chain-sound/exact, zip-sound/exact, merge-sound/exact, flat-sound/exact
--                    `Chained`, `Zipped`, `Merged`, `Flattened` are the exact images of the
--                    run semantics, for non-empty givens.
--   chain-each, chain-converse-fails-stall, chain-converse-fails-end, chain-unit, plain-not-top
--                    a need met by each is met by the chain; not conversely, and the first
--                    stream's END is hidden by the second as well as its stall; `Plain` is
--                    the unit of `Chained` but not the top of the order.
--   pair-stops-when-both-stop   `machines::Pair` on a finite input: it yields max(a, b)
--                    items, and it stops exactly when both parts have stopped.
--   longer-literal, longer-rust-imprecise   `Longer` is `Merged` of the parts' images:
--                    exact for literal parts; with Rust's `Stopping` it adds `stalls`.
--   lane-server      a lane of `EachKey`/`EachSide` reads a filter of the input: pulled back
--                    through `Filtering`, a server's {never} is `Refused`, not {never}.
--   interleaved-misses   a `Tee` may never read a side again: `Merged` misses `never` beside
--                    a side that only stalls (literal; covered by the convention).

module Behaviour where

open import Prelude
open import Lattice

⊥-elim : {A : Set} → ⊥ → A
⊥-elim ()

------------------------------------------------------------------------
-- Runs.

data Run : Set where
  done  : ℕ → Run
  stuck : ℕ → Run
  endless : Run

atom : Run → Atom
atom (done _)  = ends
atom (stuck _) = stalls
atom endless   = never

-- One more item in front.
more : Run → Run
more (done n)  = done (suc n)
more (stuck n) = stuck (suc n)
more endless   = endless

atom-more : ∀ r → atom (more r) ≡ atom r
atom-more (done _)  = refl
atom-more (stuck _) = refl
atom-more endless   = refl

-- A run of each atom, with no items.
wit : Atom → Run
wit ends   = done 0
wit stalls = stuck 0
wit never  = endless

atom-wit : ∀ a → atom (wit a) ≡ a
atom-wit ends   = refl
atom-wit stalls = refl
atom-wit never  = refl

wit∈ : ∀ {P} a → a ∈ P → atom (wit a) ∈ P
wit∈ {P} a m = subst (_∈ P) (sym (atom-wit a)) m

------------------------------------------------------------------------
-- Soundness and exactness of a relation for a semantics of one adapter.

Sem : Set₁
Sem = Run → Run → Set

Sound : Rel → Sem → Set
Sound R S = ∀ r r′ → S r r′ → atom r′ ∈ at R (atom r)

Exact : Rel → Sem → Set
Exact R S = ∀ a b → b ∈ at R a → Σ Run λ r → Σ Run λ r′ → (atom r ≡ a) × S r r′ × (atom r′ ≡ b)

sound-image : ∀ R S P → Sound R S → ∀ r r′ → atom r ∈ P → S r r′ → atom r′ ∈ image R P
sound-image R S P snd r r′ m sr = image-∈ R P (atom r) (atom r′) m (snd r r′ sr)

-- An exact relation's image is the least sound claim.
exact-least : ∀ R S P Q → Exact R S → (∀ r r′ → atom r ∈ P → S r r′ → atom r′ ∈ Q) → image R P ⊆ Q
exact-least R S P Q ex ok b m =
  let (a , pa , q) = ∈-image R P b m
      (r , r′ , ra , sr , rb) = ex a b q
  in subst (_∈ Q) rb (ok r r′ (subst (_∈ P) (sym ra) pa) sr)

------------------------------------------------------------------------
-- The convention: an endless run is covered by a claim of `stalls`.

infix 4 _⊨C_
_⊨C_ : Run → Fin → Set
r ⊨C P = (atom r ∈ P) ⊎ ((atom r ≡ never) × (stalls ∈ P))

SoundC : Rel → Sem → Set
SoundC R S = ∀ r r′ → S r r′ → r′ ⊨C at R (atom r)

-- What the stall row of a relation must say for the convention to compose: whatever the
-- relation does to an endless input, it says (up to the convention) of a stalling one.
StallCovers : Rel → Set
StallCovers R = ∀ b → b ∈ at R never → (b ∈ at R stalls) ⊎ ((b ≡ never) × (stalls ∈ at R stalls))

soundC-image : ∀ R S P → SoundC R S → StallCovers R → ∀ r r′ → r ⊨C P → S r r′ → r′ ⊨C image R P
soundC-image R S P sc cov r r′ (inl ap) sr with sc r r′ sr
... | inl m        = inl (image-∈ R P (atom r) (atom r′) ap m)
... | inr (eq , st) = inr (eq , image-∈ R P (atom r) stalls ap st)
soundC-image R S P sc cov r r′ (inr (rn , sp)) sr with sc r r′ sr
... | inl m with cov (atom r′) (subst (λ a → atom r′ ∈ at R a) rn m)
...   | inl m₂        = inl (image-∈ R P stalls (atom r′) sp m₂)
...   | inr (eq , st) = inr (eq , image-∈ R P stalls stalls sp st)
soundC-image R S P sc cov r r′ (inr (rn , sp)) sr | inr (eq , st) with cov stalls (subst (λ a → stalls ∈ at R a) rn st)
...   | inl m₃ = inr (eq , image-∈ R P stalls stalls sp m₃)
...   | inr (() , _)

literal⇒C : ∀ R S → Sound R S → SoundC R S
literal⇒C R S snd r r′ sr = inl (snd r r′ sr)

-- Under the convention, the need of reading to the end covers every run.
ends-vacuousC : ∀ r → r ⊨C endsOrStalls
ends-vacuousC (done _)  = inl tt
ends-vacuousC (stuck _) = inl tt
ends-vacuousC endless   = inr (refl , tt)

-- ... while a server's need {never} keeps its meaning: it covers only endless runs.
server-meaningC : ∀ r → r ⊨C neverEnds → atom r ≡ never
server-meaningC (done _)  (inl ())
server-meaningC (done _)  (inr (() , _))
server-meaningC (stuck _) (inl ())
server-meaningC (stuck _) (inr (() , _))
server-meaningC endless   _ = refl

------------------------------------------------------------------------
-- take(k).

takeR : ℕ → Run → Run
takeR zero    _               = done 0
takeR (suc k) (done zero)     = done 0
takeR (suc k) (done (suc n))  = more (takeR k (done n))
takeR (suc k) (stuck zero)    = stuck 0
takeR (suc k) (stuck (suc n)) = more (takeR k (stuck n))
takeR (suc k) endless         = more (takeR k endless)

TakeSem : Sem
TakeSem r r′ = Σ ℕ λ k → takeR k r ≡ r′

take-atom : ∀ k r → atom (takeR k r) ∈ at taking (atom r)
take-atom zero    (done _)        = tt
take-atom zero    (stuck _)       = tt
take-atom zero    endless         = tt
take-atom (suc k) (done zero)     = tt
take-atom (suc k) (done (suc n))  = subst (_∈ alwaysEnds) (sym (atom-more (takeR k (done n)))) (take-atom k (done n))
take-atom (suc k) (stuck zero)    = tt
take-atom (suc k) (stuck (suc n)) = subst (_∈ endsOrStalls) (sym (atom-more (takeR k (stuck n)))) (take-atom k (stuck n))
take-atom (suc k) endless         = subst (_∈ alwaysEnds) (sym (atom-more (takeR k endless))) (take-atom k endless)

take-sound : Sound taking TakeSem
take-sound r r′ (k , refl) = take-atom k r

take-exact : Exact taking TakeSem
take-exact ends   ends   _ = done 0 , done 0 , refl , (0 , refl) , refl
take-exact stalls ends   _ = stuck 0 , done 0 , refl , (0 , refl) , refl
take-exact stalls stalls _ = stuck 0 , stuck 0 , refl , (1 , refl) , refl
take-exact never  ends   _ = endless , done 0 , refl , (0 , refl) , refl
take-exact ends   stalls ()
take-exact ends   never  ()
take-exact stalls never  ()
take-exact never  stalls ()
take-exact never  never  ()

------------------------------------------------------------------------
-- filter(p): which items pass is the predicate's; over an endless run either infinitely
-- many pass, or from some point none does and the search for the next never returns.

count : List Bool → ℕ
count []           = 0
count (true ∷ bs)  = suc (count bs)
count (false ∷ bs) = count bs

countTo : (ℕ → Bool) → ℕ → ℕ
countTo p zero    = 0
countTo p (suc n) = count (p n ∷ []) + countTo p n

data FiltSem : Sem where
  f-done   : (bs : List Bool) → FiltSem (done (length bs)) (done (count bs))
  f-stuck  : (bs : List Bool) → FiltSem (stuck (length bs)) (stuck (count bs))
  f-inf    : (p : ℕ → Bool) → (∀ n → Σ ℕ λ m → T (p (n + m))) → FiltSem endless endless
  f-starve : (p : ℕ → Bool) (n : ℕ) → (∀ m → T (not (p (n + m)))) → FiltSem endless (stuck (countTo p n))

filter-sound : Sound filtering FiltSem
filter-sound _ _ (f-done _)       = tt
filter-sound _ _ (f-stuck _)      = tt
filter-sound _ _ (f-inf _ _)      = tt
filter-sound _ _ (f-starve _ _ _) = tt

filter-exact : Exact filtering FiltSem
filter-exact ends   ends   _ = done 0 , done 0 , refl , f-done [] , refl
filter-exact stalls stalls _ = stuck 0 , stuck 0 , refl , f-stuck [] , refl
filter-exact never  never  _ = endless , endless , refl , f-inf (λ _ → true) (λ n → 0 , tt) , refl
filter-exact never  stalls _ = endless , stuck 0 , refl , f-starve (λ _ → false) 0 (λ m → tt) , refl
filter-exact ends   stalls ()
filter-exact ends   never  ()
filter-exact stalls ends   ()
filter-exact stalls never  ()
filter-exact never  ends   ()

------------------------------------------------------------------------
-- cycle, and what keeps every behaviour.

cycleR : Run → Run
cycleR (done zero)    = done 0
cycleR (done (suc n)) = endless
cycleR (stuck n)      = stuck n
cycleR endless        = endless

CycleSem KeepSem : Sem
CycleSem r r′ = cycleR r ≡ r′
KeepSem  r r′ = r ≡ r′

cycle-sound : Sound cycling CycleSem
cycle-sound (done zero)    _ refl = tt
cycle-sound (done (suc n)) _ refl = tt
cycle-sound (stuck n)      _ refl = tt
cycle-sound endless        _ refl = tt

cycle-exact : Exact cycling CycleSem
cycle-exact ends   ends   _ = done 0 , done 0 , refl , refl , refl
cycle-exact ends   never  _ = done 1 , endless , refl , refl , refl
cycle-exact stalls stalls _ = stuck 0 , stuck 0 , refl , refl , refl
cycle-exact never  never  _ = endless , endless , refl , refl , refl
cycle-exact ends   stalls ()
cycle-exact stalls ends   ()
cycle-exact stalls never  ()
cycle-exact never  ends   ()
cycle-exact never  stalls ()

keep-sound : Sound keeping KeepSem
keep-sound (done _)  _ refl = tt
keep-sound (stuck _) _ refl = tt
keep-sound endless   _ refl = tt

keep-exact : Exact keeping KeepSem
keep-exact ends   ends   _ = done 0 , done 0 , refl , refl , refl
keep-exact stalls stalls _ = stuck 0 , stuck 0 , refl , refl , refl
keep-exact never  never  _ = endless , endless , refl , refl , refl
keep-exact ends   stalls ()
keep-exact ends   never  ()
keep-exact stalls ends   ()
keep-exact stalls never  ()
keep-exact never  ends   ()
keep-exact never  stalls ()

------------------------------------------------------------------------
-- A machine that may stop (`Break`): one yield per item until the stop, if it comes.

lt : ℕ → ℕ → Bool
lt _       zero    = false
lt zero    (suc _) = true
lt (suc k) (suc n) = lt k n

-- The run gives an item k+1 (where a stop can fall).
Has : Run → ℕ → Set
Has (done n)  k = T (lt k n)
Has (stuck n) k = T (lt k n)
Has endless   _ = ⊤

data StopSem : Sem where
  s-on    : ∀ r → StopSem r r                        -- no Break comes
  s-break : ∀ r k → Has r k → StopSem r (done k)     -- Break at item k+1

-- What such a machine does, literally.
stopLit : Rel
stopLit = rel alwaysEnds endsOrStalls neverStalls

stopLit-sound : Sound stopLit StopSem
stopLit-sound (done _)  _ (s-on _)       = tt
stopLit-sound (stuck _) _ (s-on _)       = tt
stopLit-sound endless   _ (s-on _)       = tt
stopLit-sound (done _)  _ (s-break _ _ _) = tt
stopLit-sound (stuck _) _ (s-break _ _ _) = tt
stopLit-sound endless   _ (s-break _ _ _) = tt

stopLit-exact : Exact stopLit StopSem
stopLit-exact ends   ends   _ = done 0 , done 0 , refl , s-on _ , refl
stopLit-exact stalls ends   _ = stuck 1 , done 0 , refl , s-break (stuck 1) 0 tt , refl
stopLit-exact stalls stalls _ = stuck 0 , stuck 0 , refl , s-on _ , refl
stopLit-exact never  ends   _ = endless , done 0 , refl , s-break endless 0 tt , refl
stopLit-exact never  never  _ = endless , endless , refl , s-on _ , refl
stopLit-exact ends   stalls ()
stopLit-exact ends   never  ()
stopLit-exact stalls never  ()
stopLit-exact never  stalls ()

-- FINDING: Rust's `Stopping` misses the endless run a stop that never comes leaves.
stopping-unsound : Σ Run λ r → Σ Run λ r′ → StopSem r r′ × (atom r′ ∉ at stopping (atom r))
stopping-unsound = endless , endless , s-on endless , (λ ())

-- ... and adds `stalls` for an endless input, which no machine of one yield per item shows.
stopping-adds-stall : stalls ∈ at stopping never × (∀ r′ → StopSem endless r′ → atom r′ ≢ stalls)
stopping-adds-stall = tt , λ { _ (s-on _) () ; _ (s-break _ _ _) () }

-- Under the convention it is sound.
stopping-soundC : SoundC stopping StopSem
stopping-soundC (done _)  _ (s-on _)        = inl tt
stopping-soundC (stuck _) _ (s-on _)        = inl tt
stopping-soundC endless   _ (s-on _)        = inr (refl , tt)
stopping-soundC (done _)  _ (s-break _ _ _) = inl tt
stopping-soundC (stuck _) _ (s-break _ _ _) = inl tt
stopping-soundC endless   _ (s-break _ _ _) = inl tt

-- Every table of `execution.rs` lets the convention compose.
covers-taking : StallCovers taking
covers-taking ends   _ = inl tt
covers-taking stalls ()
covers-taking never  ()
covers-filtering : StallCovers filtering
covers-filtering ends   ()
covers-filtering stalls _ = inl tt
covers-filtering never  _ = inr (refl , tt)
covers-stopping : StallCovers stopping
covers-stopping ends   _ = inl tt
covers-stopping stalls _ = inl tt
covers-stopping never  ()
covers-cycling : StallCovers cycling
covers-cycling ends   ()
covers-cycling stalls ()
covers-cycling never  _ = inr (refl , tt)
covers-keeping : StallCovers keeping
covers-keeping ends   ()
covers-keeping stalls ()
covers-keeping never  _ = inr (refl , tt)

-- A source the crate cannot see (`from_std`) claims {ends, stalls}: `from_std(0..)` is an
-- endless run, which the claim misses literally and covers by the convention.
from-std-literal : never ∉ endsOrStalls
from-std-literal ()
from-std-convention : endless ⊨C endsOrStalls
from-std-convention = ends-vacuousC endless

------------------------------------------------------------------------
-- A fold: a machine, then a reader to the end. Its two meets.

fold-bound : ∀ R S want P → Sound R S → P ⊆ want ∩ pre∀ R endsOrStalls
           → ∀ r r′ → atom r ∈ P → S r r′ → (atom r ∈ want) × (atom r′ ∈ endsOrStalls)
fold-bound R S want P snd ok r r′ m sr =
  let (pn , pr) = fst (meet-exact P want (pre∀ R endsOrStalls)) ok
  in pn (atom r) m , ∈-pre∀ R endsOrStalls (atom r) (pr (atom r) m) (atom r′) (snd r r′ sr)

fold-bound-weakest : ∀ R S P → Exact R S → (∀ r r′ → atom r ∈ P → S r r′ → atom r′ ∈ endsOrStalls)
                   → P ⊆ pre∀ R endsOrStalls
fold-bound-weakest R S P ex ok = fst (galois R P endsOrStalls) (exact-least R S P endsOrStalls ex ok)

-- `try_fold`: Ends pulled back through After<Folds, Stops>. `Folds` keeps the finiteness,
-- so it is the pullback through the stop. Rust's accepts a stream that never ends ...
try-fold-rust : pre∀ stopping endsOrStalls ≡ anyEnding
try-fold-rust = refl
-- ... the literal one refuses it ...
try-fold-literal : pre∀ stopLit endsOrStalls ≡ endsOrStalls
try-fold-literal = refl
-- ... and rightly: a state that never refuses, over a stream that never ends, never returns.
try-fold-diverges : StopSem endless endless × never ∉ endsOrStalls
try-fold-diverges = s-on endless , (λ ())

------------------------------------------------------------------------
-- chain: a, then b if a ends.

chainR : Run → Run → Run
chainR (done zero)    b = b
chainR (done (suc n)) b = more (chainR (done n) b)
chainR (stuck n)      _ = stuck n
chainR endless        _ = endless

chain-sound : ∀ P Q a b → atom a ∈ P → atom b ∈ Q → atom (chainR a b) ∈ chainedF P Q
chain-sound ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ (done zero) (done _)  pa pb = ∧-T pa pb
chain-sound ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ (done zero) (stuck _) pa pb = ∨-Tʳ {s₁} (∧-T pa pb)
chain-sound ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ (done zero) endless   pa pb = ∨-Tʳ {e₁} (∧-T pa pb)
chain-sound P Q (done (suc n)) b pa pb =
  subst (_∈ chainedF P Q) (sym (atom-more (chainR (done n) b))) (chain-sound P Q (done n) b pa pb)
chain-sound ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ (stuck _) b pa pb = ∨-Tˡ pa
chain-sound ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ endless   b pa pb = ∨-Tˡ pa

chain-exact : ∀ P Q → NonEmpty Q → ∀ c → c ∈ chainedF P Q
            → Σ Run λ a → Σ Run λ b → (atom a ∈ P) × (atom b ∈ Q) × (atom (chainR a b) ≡ c)
chain-exact ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ _ ends m =
  done 0 , done 0 , fst (T-∧ m) , snd (T-∧ {h₁} m) , refl
chain-exact ⟨ h₁ , s₁ , e₁ ⟩ Q (q , qm) stalls m with T-∨ {s₁} m
... | inl p = stuck 0 , wit q , p , wit∈ {Q} q qm , refl
chain-exact ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ _ stalls m | inr x = done 0 , stuck 0 , fst (T-∧ x) , snd (T-∧ {h₁} x) , refl
chain-exact ⟨ h₁ , s₁ , e₁ ⟩ Q (q , qm) never m with T-∨ {e₁} m
... | inl p = endless , wit q , p , wit∈ {Q} q qm , refl
chain-exact ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ _ never m | inr x = done 0 , endless , fst (T-∧ x) , snd (T-∧ {h₁} x) , refl

-- The chain gives no behaviour neither gives ...
chained⊆∪ : ∀ P Q → chainedF P Q ⊆ P ∪ Q
chained⊆∪ ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ ends   m = ∨-Tˡ {h₁} {h₂} (fst (T-∧ {h₁} {h₂} m))
chained⊆∪ ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ stalls m with T-∨ {s₁} m
... | inl p = ∨-Tˡ p
... | inr x = ∨-Tʳ {s₁} (snd (T-∧ {h₁} x))
chained⊆∪ ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ never  m with T-∨ {e₁} m
... | inl p = ∨-Tˡ p
... | inr x = ∨-Tʳ {e₁} (snd (T-∧ {h₁} x))

-- ... so a need met by each is met by the chain (the law `execution.rs` now states).
chain-each : ∀ P Q N → P ⊆ N → Q ⊆ N → chainedF P Q ⊆ N
chain-each P Q N p q = ⊆-trans (chained⊆∪ P Q) (snd (join-exact P Q N) (p , q))

-- The converse fails where the first stream stalls (it hides the second) ...
chain-converse-fails-stall : (chainedF alwaysStalls neverEnds ⊆ endsOrStalls) × ¬ (neverEnds ⊆ endsOrStalls)
chain-converse-fails-stall = (λ { ends () ; stalls _ → tt ; never () }) , (λ p → p never tt)

-- ... and also where the first stream always ENDS: its end is hidden by the second. A
-- server accepts `vec![1].chain(forever)` and refuses `vec![1]`.
chain-converse-fails-end : (chainedF alwaysEnds neverEnds ⊆ neverEnds) × ¬ (alwaysEnds ⊆ neverEnds)
chain-converse-fails-end = (λ { ends () ; stalls () ; never _ → tt }) , (λ p → p ends tt)

-- `Plain`'s finiteness is the unit of `Chained`, both sides, and the chain is idempotent.
chain-unitˡ : ∀ P → chainedF alwaysEnds P ≡ P
chain-unitˡ ⟨ _ , _ , _ ⟩ = refl

chain-unitʳ : ∀ P → chainedF P alwaysEnds ≡ P
chain-unitʳ ⟨ true  , s , e ⟩ = cong₂ (λ x y → ⟨ true , x , y ⟩) (∨-false s) (∨-false e)
  where
  ∨-false : ∀ b → (b ∨ false) ≡ b
  ∨-false true  = refl
  ∨-false false = refl
chain-unitʳ ⟨ false , s , e ⟩ = cong₂ (λ x y → ⟨ false , x , y ⟩) (∨-false s) (∨-false e)
  where
  ∨-false : ∀ b → (b ∨ false) ≡ b
  ∨-false true  = refl
  ∨-false false = refl

chain-idem : ∀ P → chainedF P P ≡ P
chain-idem ⟨ true  , true  , true  ⟩ = refl
chain-idem ⟨ true  , true  , false ⟩ = refl
chain-idem ⟨ true  , false , true  ⟩ = refl
chain-idem ⟨ true  , false , false ⟩ = refl
chain-idem ⟨ false , true  , true  ⟩ = refl
chain-idem ⟨ false , true  , false ⟩ = refl
chain-idem ⟨ false , false , true  ⟩ = refl
chain-idem ⟨ false , false , false ⟩ = refl

-- `Plain` is not the top of the order any more (`execution.rs`: "Plain, which is the top
-- of the order"; `Meet.plain-is-top`): it does not meet a server's need.
plain-not-top : ¬ (alwaysEnds ⊆ neverEnds)
plain-not-top p = p ends tt

------------------------------------------------------------------------
-- zip: a is asked first; then b.

zipR : Run → Run → Run
zipR (done zero)     _               = done 0
zipR (stuck zero)    _               = stuck 0
zipR endless         b               = b
zipR (done (suc n))  (done zero)     = done 0
zipR (done (suc n))  (stuck zero)    = stuck 0
zipR (done (suc n))  (done (suc m))  = more (zipR (done n) (done m))
zipR (done (suc n))  (stuck (suc m)) = more (zipR (done n) (stuck m))
zipR (done (suc n))  endless         = more (zipR (done n) endless)
zipR (stuck (suc n)) (done zero)     = done 0
zipR (stuck (suc n)) (stuck zero)    = stuck 0
zipR (stuck (suc n)) (done (suc m))  = more (zipR (stuck n) (done m))
zipR (stuck (suc n)) (stuck (suc m)) = more (zipR (stuck n) (stuck m))
zipR (stuck (suc n)) endless         = more (zipR (stuck n) endless)

zip-sound : ∀ P Q a b → atom a ∈ P → atom b ∈ Q → atom (zipR a b) ∈ zippedF P Q
zip-sound ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ = go
  where
  P = ⟨ h₁ , s₁ , e₁ ⟩
  Q = ⟨ h₂ , s₂ , e₂ ⟩
  up : ∀ r → atom r ∈ zippedF P Q → atom (more r) ∈ zippedF P Q
  up r m = subst (_∈ zippedF P Q) (sym (atom-more r)) m
  go : ∀ a b → atom a ∈ P → atom b ∈ Q → atom (zipR a b) ∈ zippedF P Q
  go (done zero)     _               pa pb = ∨-Tˡ pa
  go (stuck zero)    _               pa pb = ∨-Tˡ pa
  go endless         (done _)        pa pb = ∨-Tʳ {h₁} pb
  go endless         (stuck _)       pa pb = ∨-Tʳ {s₁} pb
  go endless         endless         pa pb = ∧-T pa pb
  go (done (suc n))  (done zero)     pa pb = ∨-Tʳ {h₁} pb
  go (done (suc n))  (stuck zero)    pa pb = ∨-Tʳ {s₁} pb
  go (done (suc n))  (done (suc m))  pa pb = up (zipR (done n) (done m)) (go (done n) (done m) pa pb)
  go (done (suc n))  (stuck (suc m)) pa pb = up (zipR (done n) (stuck m)) (go (done n) (stuck m) pa pb)
  go (done (suc n))  endless         pa pb = up (zipR (done n) endless) (go (done n) endless pa pb)
  go (stuck (suc n)) (done zero)     pa pb = ∨-Tʳ {h₁} pb
  go (stuck (suc n)) (stuck zero)    pa pb = ∨-Tʳ {s₁} pb
  go (stuck (suc n)) (done (suc m))  pa pb = up (zipR (stuck n) (done m)) (go (stuck n) (done m) pa pb)
  go (stuck (suc n)) (stuck (suc m)) pa pb = up (zipR (stuck n) (stuck m)) (go (stuck n) (stuck m) pa pb)
  go (stuck (suc n)) endless         pa pb = up (zipR (stuck n) endless) (go (stuck n) endless pa pb)

-- A run of each atom with one item: a side asked second can end the zip first.
wit1 : Atom → Run
wit1 ends   = done 1
wit1 stalls = stuck 1
wit1 never  = endless

atom-wit1 : ∀ a → atom (wit1 a) ≡ a
atom-wit1 ends   = refl
atom-wit1 stalls = refl
atom-wit1 never  = refl

zip-after1-ends : ∀ a → zipR (wit1 a) (done 0) ≡ done 0
zip-after1-ends ends   = refl
zip-after1-ends stalls = refl
zip-after1-ends never  = refl

zip-after1-stalls : ∀ a → zipR (wit1 a) (stuck 0) ≡ stuck 0
zip-after1-stalls ends   = refl
zip-after1-stalls stalls = refl
zip-after1-stalls never  = refl

zip-exact : ∀ P Q → NonEmpty P → NonEmpty Q → ∀ c → c ∈ zippedF P Q
          → Σ Run λ a → Σ Run λ b → (atom a ∈ P) × (atom b ∈ Q) × (atom (zipR a b) ≡ c)
zip-exact ⟨ h₁ , s₁ , e₁ ⟩ Q _ (q , qm) ends m with T-∨ {h₁} m
... | inl p = done 0 , wit q , p , wit∈ {Q} q qm , refl
zip-exact P ⟨ h₂ , s₂ , e₂ ⟩ (p , pm) _ ends m | inr x =
  wit1 p , done 0 , subst (_∈ P) (sym (atom-wit1 p)) pm , x , cong atom (zip-after1-ends p)
zip-exact ⟨ h₁ , s₁ , e₁ ⟩ Q _ (q , qm) stalls m with T-∨ {s₁} m
... | inl p = stuck 0 , wit q , p , wit∈ {Q} q qm , refl
zip-exact P ⟨ h₂ , s₂ , e₂ ⟩ (p , pm) _ stalls m | inr x =
  wit1 p , stuck 0 , subst (_∈ P) (sym (atom-wit1 p)) pm , x , cong atom (zip-after1-stalls p)
zip-exact ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ _ _ never m = endless , endless , fst (T-∧ m) , snd (T-∧ {e₁} m) , refl

------------------------------------------------------------------------
-- merge (and a join's reading, and two streams read in turn until both end): read in
-- turn, a side that ended is skipped, a stall on either side is reached and blocks. The
-- item counts do not change the atom (each finite side's last call is reached after
-- finitely many turns), so the model is the atoms.

mergeA : Atom → Atom → Atom
mergeA ends   ends   = ends
mergeA stalls _      = stalls
mergeA ends   stalls = stalls
mergeA never  stalls = stalls
mergeA ends   never  = never
mergeA never  ends   = never
mergeA never  never  = never

merge-sound : ∀ P Q a b → a ∈ P → b ∈ Q → mergeA a b ∈ mergedF P Q
merge-sound ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ ends   ends   pa pb = ∧-T pa pb
merge-sound ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ stalls _      pa pb = ∨-Tˡ pa
merge-sound ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ ends   stalls pa pb = ∨-Tʳ {s₁} pb
merge-sound ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ never  stalls pa pb = ∨-Tʳ {s₁} pb
merge-sound ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ ends   never  pa pb = ∨-Tʳ {e₁ ∧ (h₂ ∨ e₂)} (∧-T pb pa)
merge-sound ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ never  ends   pa pb = ∨-Tˡ (∧-T pa (∨-Tˡ pb))
merge-sound ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ never  never  pa pb = ∨-Tˡ (∧-T pa (∨-Tʳ {h₂} pb))

merge-stallsʳ : ∀ a → mergeA a stalls ≡ stalls
merge-stallsʳ ends   = refl
merge-stallsʳ stalls = refl
merge-stallsʳ never  = refl

merge-exact : ∀ P Q → NonEmpty P → NonEmpty Q → ∀ c → c ∈ mergedF P Q
            → Σ Atom λ a → Σ Atom λ b → (a ∈ P) × (b ∈ Q) × (mergeA a b ≡ c)
merge-exact ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ _ _ ends m = ends , ends , fst (T-∧ m) , snd (T-∧ {h₁} m) , refl
merge-exact ⟨ h₁ , s₁ , e₁ ⟩ Q _ (q , qm) stalls m with T-∨ {s₁} m
... | inl p = stalls , q , p , qm , refl
merge-exact P ⟨ h₂ , s₂ , e₂ ⟩ (p , pm) _ stalls m | inr x = p , stalls , pm , x , merge-stallsʳ p
merge-exact ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ _ _ never m with T-∨ {e₁ ∧ (h₂ ∨ e₂)} m
... | inr x = ends , never , snd (T-∧ {e₂} x) , fst (T-∧ x) , refl
... | inl x with T-∨ {h₂} (snd (T-∧ {e₁} x))
...   | inl y = never , ends , fst (T-∧ x) , y , refl
...   | inr y = never , never , fst (T-∧ x) , y , refl

------------------------------------------------------------------------
-- flat_map: each outer item read as an inner stream (atoms in Q), to its end.

data NotEnds : Atom → Set where
  ns : NotEnds stalls
  nn : NotEnds never

data FlatSem (Q : Fin) : Atom → Atom → Set where
  fo-done   : FlatSem Q ends ends                 -- the outer ends; every inner read ended
  fo-stuck  : FlatSem Q stalls stalls             -- the outer stalls after inners that ended
  fo-inner  : ∀ o c → c ∈ Q → NotEnds c → FlatSem Q o c   -- an inner that does not end is reached
  fo-inf    : ends ∈ Q → FlatSem Q never never    -- inners end, infinitely many items in all
  fo-starve : ends ∈ Q → FlatSem Q never stalls   -- inners end, finitely many items: no next one

flat-sound : ∀ P Q o c → o ∈ P → FlatSem Q o c → c ∈ flattenedF P Q
flat-sound ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ .ends   .ends   po fo-done  = po
flat-sound ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ .stalls .stalls po fo-stuck = ∨-Tˡ po
flat-sound ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ o .stalls po (fo-inner _ _ m ns) = ∨-Tʳ {s₁} (∨-Tˡ m)
flat-sound ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ o .never  po (fo-inner _ _ m nn) = ∨-Tˡ m
flat-sound ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ .never .never  po (fo-inf q)    = ∨-Tʳ {e₂} (∧-T po q)
flat-sound ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ .never .stalls po (fo-starve q) = ∨-Tʳ {s₁} (∨-Tʳ {s₂} (∧-T po q))

flat-exact : ∀ P Q → NonEmpty P → ∀ c → c ∈ flattenedF P Q → Σ Atom λ o → (o ∈ P) × FlatSem Q o c
flat-exact ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ _ ends m = ends , m , fo-done
flat-exact ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ (p , pm) stalls m with T-∨ {s₁} m
... | inl x = stalls , x , fo-stuck
... | inr y with T-∨ {s₂} y
...   | inl x = p , pm , fo-inner p stalls x ns
...   | inr x = never , fst (T-∧ x) , fo-starve (snd (T-∧ {e₁} x))
flat-exact ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ (p , pm) never m with T-∨ {e₂} m
... | inl x = p , pm , fo-inner p never x nn
... | inr x = never , fst (T-∧ x) , fo-inf (snd (T-∧ {e₁} x))

-- `Joined` (a filter of a merge) is a merge flattened into finite blocks: the same set.
joined-is-flat : ∀ P → image filtering P ≡ flattenedF P alwaysEnds
joined-is-flat ⟨ true  , true  , true  ⟩ = refl
joined-is-flat ⟨ true  , true  , false ⟩ = refl
joined-is-flat ⟨ true  , false , true  ⟩ = refl
joined-is-flat ⟨ true  , false , false ⟩ = refl
joined-is-flat ⟨ false , true  , true  ⟩ = refl
joined-is-flat ⟨ false , true  , false ⟩ = refl
joined-is-flat ⟨ false , false , true  ⟩ = refl
joined-is-flat ⟨ false , false , false ⟩ = refl

------------------------------------------------------------------------
-- `machines::Pair`: two machines on one input, each until it stops; a stopped part yields
-- nothing; the pair yields while either part does and stops when both have.

infixl 6 _⊔_
_⊔_ : ℕ → ℕ → ℕ
zero  ⊔ m     = m
suc n ⊔ zero  = suc n
suc n ⊔ suc m = suc (n ⊔ m)

⊔-zero : ∀ n → (n ⊔ zero) ≡ n
⊔-zero zero    = refl
⊔-zero (suc n) = refl

data Lane (St : Set) : Set where
  live : St → Lane St
  dead : Lane St

sucF : ℕ × Bool → ℕ × Bool
sucF (n , b) = suc n , b

-- One machine's lane: `true` from a step is `Continue` (it yields), `false` is `Break`.
module Lanes {X St : Set} (step : St → X → St × Bool) where
  after : St × Bool → Lane St × Bool
  after (s , true)  = live s , true
  after (s , false) = dead , false

  laneStep : Lane St → X → Lane St × Bool
  laneStep (live s) x = after (step s x)
  laneStep dead     x = dead , false

  -- Items yielded, and whether it stopped.
  mutual
    runLane : Lane St → List X → ℕ × Bool
    runLane dead     _        = 0 , true
    runLane (live s) []       = 0 , false
    runLane (live s) (x ∷ xs) = goL (after (step s x)) xs

    goL : Lane St × Bool → List X → ℕ × Bool
    goL (l , true)  xs = sucF (runLane l xs)
    goL (l , false) xs = 0 , true

module PairOf {X S₁ S₂ : Set} (step₁ : S₁ → X → S₁ × Bool) (step₂ : S₂ → X → S₂ × Bool) where
  open Lanes step₁ using () renaming (after to after₁; laneStep to lane₁; runLane to run₁; goL to go₁)
  open Lanes step₂ using () renaming (after to after₂; laneStep to lane₂; runLane to run₂; goL to go₂)

  mutual
    runPair : Lane S₁ → Lane S₂ → List X → ℕ × Bool
    runPair a b []       = 0 , false
    runPair a b (x ∷ xs) = goP (lane₁ a x) (lane₂ b x) xs

    goP : Lane S₁ × Bool → Lane S₂ × Bool → List X → ℕ × Bool
    goP (a′ , true)  (b′ , _)     xs = sucF (runPair a′ b′ xs)
    goP (a′ , false) (b′ , true)  xs = sucF (runPair a′ b′ xs)
    goP (a′ , false) (b′ , false) xs = 0 , true

  combine : ℕ × Bool → ℕ × Bool → ℕ × Bool
  combine (n , p) (m , q) = (n ⊔ m) , (p ∧ q)

  data Alive : Lane S₁ → Lane S₂ → Set where
    left  : ∀ {s b} → Alive (live s) b
    right : ∀ {a s} → Alive a (live s)

  sucF-⊔0 : ∀ r → sucF (combine r (0 , true)) ≡ combine (sucF r) (0 , true)
  sucF-⊔0 (n , p) = cong (λ k → suc k , (p ∧ true)) (⊔-zero n)

  -- THEOREM. It yields as many items as the longer part, and stops exactly when both stop.
  mutual
    pair-stops-when-both-stop : ∀ a b xs → Alive a b → runPair a b xs ≡ combine (run₁ a xs) (run₂ b xs)
    pair-stops-when-both-stop (live s) (live t) []       _ = refl
    pair-stops-when-both-stop (live s) dead     []       _ = refl
    pair-stops-when-both-stop dead     (live t) []       _ = refl
    pair-stops-when-both-stop (live s) (live t) (x ∷ xs) _ = ll (step₁ s x) (step₂ t x) xs
    pair-stops-when-both-stop (live s) dead     (x ∷ xs) _ = ld (step₁ s x) xs
    pair-stops-when-both-stop dead     (live t) (x ∷ xs) _ = dl (step₂ t x) xs
    pair-stops-when-both-stop dead     dead     _        ()

    ll : ∀ r₁ r₂ xs → goP (after₁ r₁) (after₂ r₂) xs ≡ combine (go₁ (after₁ r₁) xs) (go₂ (after₂ r₂) xs)
    ll (s′ , true)  (t′ , true)  xs = cong sucF (pair-stops-when-both-stop (live s′) (live t′) xs left)
    ll (s′ , true)  (t′ , false) xs =
      trans (cong sucF (pair-stops-when-both-stop (live s′) dead xs left)) (sucF-⊔0 (run₁ (live s′) xs))
    ll (s′ , false) (t′ , true)  xs = cong sucF (pair-stops-when-both-stop dead (live t′) xs right)
    ll (s′ , false) (t′ , false) xs = refl

    ld : ∀ r₁ xs → goP (after₁ r₁) (dead , false) xs ≡ combine (go₁ (after₁ r₁) xs) (0 , true)
    ld (s′ , true)  xs =
      trans (cong sucF (pair-stops-when-both-stop (live s′) dead xs left)) (sucF-⊔0 (run₁ (live s′) xs))
    ld (s′ , false) xs = refl

    dl : ∀ r₂ xs → goP (dead , false) (after₂ r₂) xs ≡ combine (0 , true) (go₂ (after₂ r₂) xs)
    dl (t′ , true)  xs = cong sucF (pair-stops-when-both-stop dead (live t′) xs right)
    dl (t′ , false) xs = refl

  -- So over a stream that never ends (every finite prefix), the pair stops iff both do.
  pair-stops-iff-both : ∀ a b xs → Alive a b → snd (runPair a b xs) ≡ (snd (run₁ a xs) ∧ snd (run₂ b xs))
  pair-stops-iff-both a b xs al = cong snd (pair-stops-when-both-stop a b xs al)

-- `Longer` computes `Merged` of the parts' images, per input atom. For parts that yield one
-- item per input item (every machine), the images over an endless input lie in {ends, never},
-- and there `Merged` is "ends iff both may end, never iff either may go on": the pair's table
-- by `pair-stops-iff-both`. Exact.
longer-literal : ∀ h₁ e₁ h₂ e₂ → NonEmpty ⟨ h₁ , false , e₁ ⟩ → NonEmpty ⟨ h₂ , false , e₂ ⟩
               → mergedF ⟨ h₁ , false , e₁ ⟩ ⟨ h₂ , false , e₂ ⟩ ≡ ⟨ h₁ ∧ h₂ , false , e₁ ∨ e₂ ⟩
longer-literal true  true  true  true  _ _ = refl
longer-literal true  true  true  false _ _ = refl
longer-literal true  true  false true  _ _ = refl
longer-literal true  false true  true  _ _ = refl
longer-literal true  false true  false _ _ = refl
longer-literal true  false false true  _ _ = refl
longer-literal false true  true  true  _ _ = refl
longer-literal false true  true  false _ _ = refl
longer-literal false true  false true  _ _ = refl
longer-literal _ _ false false _ (ends , ())
longer-literal _ _ false false _ (stalls , ())
longer-literal _ _ false false _ (never , ())
longer-literal false false _ _ (ends , ()) _
longer-literal false false _ _ (stalls , ()) _
longer-literal false false _ _ (never , ()) _

-- `Pair(Echo, a machine that may stop)` over a stream that never ends: Echo never stops, so
-- the pair is endless. With the literal stop, `Longer` says so; with Rust's `Stopping` it
-- adds `stalls`, so a server after the pair is refused.
longer-rust-imprecise : (mergedF neverEnds (at stopLit never) ≡ neverEnds)
                      × (mergedF neverEnds (at stopping never) ≡ stallsOrEndless)
longer-rust-imprecise = refl , refl

------------------------------------------------------------------------
-- The lanes of `EachKey` and `EachSide`: a lane reads the items of its key or side, a
-- filter of the input. Rust asks the whole input the lane machine's need (`Keyed<N>`
-- keeps N's finiteness). Pulled back through `Filtering`, the needs that read to the end
-- are unchanged, and a server's is `Refused`.

lane-fold : pre∀ filtering endsOrStalls ≡ endsOrStalls
lane-fold = refl

lane-server : pre∀ filtering neverEnds ≡ refused
lane-server = refl

-- FINDING: `Keyed`'s finiteness is not sound for a lane: an input that meets {never} can
-- give a lane a run that stalls (no item of that key ever again).
lane-unsound : Σ Run λ r → Σ Run λ r′ → (atom r ∈ neverEnds) × FiltSem r r′ × (atom r′ ∉ neverEnds)
lane-unsound = endless , stuck 0 , tt , f-starve (λ _ → false) 0 (λ _ → tt) , (λ ())

------------------------------------------------------------------------
-- `execution::Interleaved` (`through_tee`, `merge_sorted`) also uses `Merged`. But a `Tee`
-- chooses the side it reads next, and may never read a side again: beside an endless side,
-- a side that stalls need not be reached. Its table: a stall on one side and an endless
-- other side give either.

data TeeSem : Atom → Atom → Atom → Set where
  t-merge  : ∀ a b → TeeSem a b (mergeA a b)          -- it reads both as a merge does
  t-starveˡ : ∀ b → TeeSem never b never              -- it never reads the right side again
  t-starveʳ : ∀ a → TeeSem a never never              -- ... or the left

teeF : Fin → Fin → Fin
teeF ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ = ⟨ h₁ ∧ h₂ , s₁ ∨ s₂ , e₁ ∨ e₂ ⟩

tee-sound : ∀ P Q a b c → NonEmpty P → NonEmpty Q → a ∈ P → b ∈ Q → TeeSem a b c → c ∈ teeF P Q
tee-sound ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ ends   ends   _ _ _ pa pb (t-merge _ _) = ∧-T pa pb
tee-sound ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ stalls _      _ _ _ pa pb (t-merge _ _) = ∨-Tˡ pa
tee-sound ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ ends   stalls _ _ _ pa pb (t-merge _ _) = ∨-Tʳ {s₁} pb
tee-sound ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ never  stalls _ _ _ pa pb (t-merge _ _) = ∨-Tʳ {s₁} pb
tee-sound ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ ends   never  _ _ _ pa pb (t-merge _ _) = ∨-Tʳ {e₁} pb
tee-sound ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ never  ends   _ _ _ pa pb (t-merge _ _) = ∨-Tˡ pa
tee-sound ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ never  never  _ _ _ pa pb (t-merge _ _) = ∨-Tˡ pa
tee-sound ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ .never b      _ _ _ pa pb (t-starveˡ _) = ∨-Tˡ pa
tee-sound ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ a      .never _ _ _ pa pb (t-starveʳ _) = ∨-Tʳ {e₁} pb

-- FINDING (literal; covered by the convention): an endless side beside one that only
-- stalls. `Merged` says it stalls; a tee that never reads the stalled side is endless.
interleaved-misses : (mergedF neverEnds alwaysStalls ≡ alwaysStalls)
                   × TeeSem never stalls never × (teeF neverEnds alwaysStalls ≡ stallsOrEndless)
interleaved-misses = refl , t-starveˡ stalls , refl
