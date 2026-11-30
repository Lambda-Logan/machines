{-# OPTIONS --without-K --safe #-}

-- THE CONTRACT LATTICE AS THE SPINE.
--
-- The crate's own Agda is imported, not re-modelled (from the crate's `agda/`, which
-- check.sh puts on the include path):
--
--   Square   `Same u c`: which arrival lists a pair of clauses calls the same; and
--            `Laws.exact`: a fold is blind to `Same u c` EXACTLY when its step keeps the
--            laws of that corner (list: none; bag: steps commute; set: commute and
--            idempotent; the fourth corner: idempotent in place). The Boom hierarchy.
--   Meet     the four clauses as data, `Sat` (the crate's `Satisfies`) as a product order.
--   Lattice  finiteness (subsets of {ends, stalls, never}) and exit (two bits).
--
-- What this file adds:
--
--   le-same        the Bool order of `Meet` (`_≤U_`, `_≤O_`) is sound for `Square.Same`:
--                  what a stronger given contract calls the same, a weaker need does too.
--   typing-sound   SOUNDNESS OF THE TYPING. A source that gives corner (u, c) relative to a
--                  reference list, read by a fold whose step keeps the laws of a need
--                  (nu, nc) with nu ≤ u, nc ≤ c, gives the fold's reference answer under
--                  every admissible schedule.
--   bag-source, set-source     the raw bin (no buffer): exactly-once arrivals in any order
--                  give the bag corner; at-least-once arrivals give the set corner.
--   ordered-source the in-order adapter gives the LIST corner (top), from any schedule.
--   ordered-any-fold   so a fold with no law at all gets `map w rs`'s answer every time.
--   ordered-feedback-fold  with feedback: a fold with no law gets the answer of a prefix of
--                  the FIFO reference run, under every schedule.
--   ordered-adjoint    the "need conversion", in `Meet`'s terms: `Sat (ordG g) n ⇔ Sat g (ordN n)`.
--   arrivals-not-strict, arrivals-ordered-strict   the two admissions the prototype shows by
--                  `compile_fail` and by compiling.
--   exit-absorbing     a fold that stops in a state no arrival changes loses nothing by
--                  stopping: the semantic content this model gives the exit clause.
--   first-*        `first` is idempotent in place and does not commute: its exact corner is
--                  (again, fixed); unsound at the bag and set corners.
--   permuted-feedback  REFUTATION: with feedback, a permutation of the arrival list
--                  changes what the adapter gives (an answer before its question is dropped).

module Spine where

open import Base
import Square as Sq
open Sq using (Same; once; again; fixed; same; symm; tran; prep; swap; retry)
import Meet as M
open M using (mayRepeat; noRetries; anyO; consO; _≤U_; _≤O_; ⟪_∣_∣_∣_⟫; ⟦_∣_∣_∣_⟧; Sat)
open import Lattice using (T; _⇔_; anyEnding; endsOrStalls; canExitEarlyG; anyExitN; never)
import Lattice as L
import Ordered

------------------------------------------------------------------------
-- The two `feed`s are one.

feed-is-feed : {S A : Set} (step : S → A → S) (s : S) (xs : List A) → Sq.feed step s xs ≡ feed step s xs
feed-is-feed step s []       = refl
feed-is-feed step s (x ∷ xs) = feed-is-feed step (step s x) xs

------------------------------------------------------------------------
-- From `Meet`'s clauses to `Square`'s corners (the flat part: no `Per`).

⌊_⌋U : M.Uniq → Sq.Uniq
⌊ noRetries ⌋U = once        -- RepeatsMatter
⌊ mayRepeat ⌋U = again       -- Idempotent

⌊_⌋O : M.Plain′ → Sq.Cons
⌊ consO ⌋O = fixed           -- ConsistentOrder
⌊ anyO  ⌋O = Sq.any          -- AnyOrder

liftU : {A : Set} {c : Sq.Cons} {xs ys : List A} (u : Sq.Uniq) → Same once c xs ys → Same u c xs ys
liftU u same          = same
liftU u (symm p)      = symm (liftU u p)
liftU u (tran p q)    = tran (liftU u p) (liftU u q)
liftU u (prep x p)    = prep x (liftU u p)
liftU u (swap x y xs) = swap x y xs

liftC : {A : Set} {u : Sq.Uniq} {xs ys : List A} (c : Sq.Cons) → Same u fixed xs ys → Same u c xs ys
liftC c same         = same
liftC c (symm p)     = symm (liftC c p)
liftC c (tran p q)   = tran (liftC c p) (liftC c q)
liftC c (prep x p)   = prep x (liftC c p)
liftC c (retry x xs) = retry x xs

-- THEOREM. `Meet`'s order is sound for `Square`'s sameness.
le-same : {A : Set} {xs ys : List A} (nu u : M.Uniq) (nc c : M.Plain′)
        → T (nu ≤U u) → T (nc ≤O c) → Same ⌊ u ⌋U ⌊ c ⌋O xs ys → Same ⌊ nu ⌋U ⌊ nc ⌋O xs ys
le-same mayRepeat mayRepeat anyO  anyO  _ _ p = p
le-same mayRepeat mayRepeat anyO  consO _ _ p = liftC Sq.any p
le-same mayRepeat mayRepeat consO consO _ _ p = p
le-same mayRepeat noRetries anyO  anyO  _ _ p = liftU again p
le-same mayRepeat noRetries anyO  consO _ _ p = liftU again (liftC Sq.any p)
le-same mayRepeat noRetries consO consO _ _ p = liftU again p
le-same noRetries noRetries anyO  anyO  _ _ p = p
le-same noRetries noRetries anyO  consO _ _ p = liftC Sq.any p
le-same noRetries noRetries consO consO _ _ p = p
le-same mayRepeat mayRepeat consO anyO  _ () _
le-same mayRepeat noRetries consO anyO  _ () _
le-same noRetries noRetries consO anyO  _ () _
le-same noRetries mayRepeat _     _     () _ _

------------------------------------------------------------------------
-- A source: something that, under each admissible schedule, hands a consumer a list of
-- arrivals; and the list a sequential reference would hand it.

record Source (A : Set) : Set₁ where
  field
    Sched : Set
    Ok    : Sched → Set
    out   : Sched → List A
    want  : List A
open Source

-- "The source provides the corner (u, c)": every admissible run is the reference, up to
-- what that corner identifies.
Gives : {A : Set} → Sq.Uniq → Sq.Cons → Source A → Set
Gives u c src = ∀ σ → Ok src σ → Same u c (out src σ) (want src)

-- THEOREM (soundness of the typing, idempotence and order clauses, flat part).
typing-sound : {A S : Set} (src : Source A) (u nu : M.Uniq) (c nc : M.Plain′)
             → Gives ⌊ u ⌋U ⌊ c ⌋O src
             → T (nu ≤U u) → T (nc ≤O c)
             → (step : S → A → S) → Sq.Laws.AsksU step ⌊ nu ⌋U → Sq.Laws.AsksC step ⌊ nc ⌋O
             → ∀ σ → Ok src σ → ∀ s → feed step s (out src σ) ≡ feed step s (want src)
typing-sound src u nu c nc gives lu lc step au ac σ ok s =
  trans (sym (feed-is-feed step s (out src σ)))
  (trans (Sq.Laws.sound step au ac (le-same nu u nc c lu lc (gives σ ok)) s)
         (feed-is-feed step s (want src)))

-- COROLLARY. Any two admissible schedules give the consumer one answer.
schedule-independent : {A S : Set} (src : Source A) (u nu : M.Uniq) (c nc : M.Plain′)
             → Gives ⌊ u ⌋U ⌊ c ⌋O src → T (nu ≤U u) → T (nc ≤O c)
             → (step : S → A → S) → Sq.Laws.AsksU step ⌊ nu ⌋U → Sq.Laws.AsksC step ⌊ nc ⌋O
             → ∀ σ σ′ → Ok src σ → Ok src σ′ → ∀ s → feed step s (out src σ) ≡ feed step s (out src σ′)
schedule-independent src u nu c nc g lu lc step au ac σ σ′ ok ok′ s =
  trans (typing-sound src u nu c nc g lu lc step au ac σ ok s)
        (sym (typing-sound src u nu c nc g lu lc step au ac σ′ ok′ s))

------------------------------------------------------------------------
-- The raw bin: answers as they arrive, no buffer (`Raced`, `Effects`'s `Arrivals`).

perm⇒same : {A : Set} {u : Sq.Uniq} {xs ys : List A} → xs ↭ ys → Same u Sq.any xs ys
perm⇒same ↭-refl         = same
perm⇒same (↭-prep x p)   = prep x (perm⇒same p)
perm⇒same (↭-swap x y p) = tran (swap x y _) (prep y (prep x (perm⇒same p)))
perm⇒same (↭-trans p q)  = tran (perm⇒same p) (perm⇒same q)

-- Exactly once, any order: a schedule is a rearrangement of the reference answers.
bag-source : {A : Set} → List A → Source A
bag-source ref₀ = record { Sched = List _ ; Ok = λ xs → xs ↭ ref₀ ; out = λ xs → xs ; want = ref₀ }

bag-gives : {A : Set} (ref₀ : List A) → Gives once Sq.any (bag-source ref₀)
bag-gives ref₀ xs p = perm⇒same p

-- At least once, any order: a schedule is any list with the reference's members.
set-source : {A : Set} → List A → Source A
set-source ref₀ = record { Sched = List _ ; Ok = λ xs → (xs Sq.⊆ ref₀) × (ref₀ Sq.⊆ xs) ; out = λ xs → xs ; want = ref₀ }

set-gives : {A : Set} (ref₀ : List A) → Gives again Sq.any (set-source ref₀)
set-gives ref₀ xs (p , q) = Sq.set-corner p q

-- A bag-level fold (steps commute) reads the raw bin with no buffer.
raced-bag-fold : {A S : Set} (ref₀ : List A) (step : S → A → S) → Sq.Laws.Commutes step
               → ∀ xs → xs ↭ ref₀ → ∀ s → feed step s xs ≡ feed step s ref₀
raced-bag-fold ref₀ step comm =
  typing-sound (bag-source ref₀) noRetries noRetries anyO anyO (bag-gives ref₀) tt tt step tt comm

-- A set-level fold (commute, idempotent) reads it even when answers repeat.
raced-set-fold : {A S : Set} (ref₀ : List A) (step : S → A → S) → Sq.Laws.Idempotent step → Sq.Laws.Commutes step
               → ∀ xs → (xs Sq.⊆ ref₀) × (ref₀ Sq.⊆ xs) → ∀ s → feed step s xs ≡ feed step s ref₀
raced-set-fold ref₀ step idem comm =
  typing-sound (set-source ref₀) mayRepeat mayRepeat anyO anyO (set-gives ref₀) tt tt step idem comm

------------------------------------------------------------------------
-- The in-order adapter, as a source.

module OrderedSource (S₀ T R : Set) (lstep : S₀ → T → S₀ × List R) (w : R → T) (window : ℕ) where

  open Ordered S₀ T R lstep w window

  -- No feedback: `map_async`, or `Ordered` around logic that asks nothing more.
  module _ (noask : ∀ s t → snd (lstep s t) ≡ []) (s₀ : S₀) (n : ℕ) (rs : List R) where
    open NoFeedback noask

    ordered-source : Source T
    ordered-source = record
      { Sched = List ℕ
      ; Ok    = λ is → All (λ slot → fst slot ∈ is) (number n rs)
      ; out   = λ is → fst (run is (start s₀ n rs))
      ; want  = map w rs }

    -- It gives the list corner: `Meet`'s top in the first two clauses.
    ordered-gives-list : Gives ⌊ noRetries ⌋U ⌊ consO ⌋O ordered-source
    ordered-gives-list is ok = Sq.equal (map-async-is-map s₀ n rs is ok)

    -- THEOREM. A fold whose step keeps NO law (list level: `Strict`) gets one answer under
    -- every schedule that brings every answer at least once.
    ordered-any-fold : {S : Set} (step : S → T → S) → ∀ is → Ok ordered-source is
                     → ∀ s → feed step s (out ordered-source is) ≡ feed step s (map w rs)
    ordered-any-fold step = typing-sound ordered-source noRetries noRetries consO consO ordered-gives-list tt tt step tt tt

  -- With feedback: under EVERY schedule a law-less fold gets the answer of a prefix of the
  -- FIFO reference run.
  ordered-feedback-fold : {S : Set} (step : S → T → S) → ∀ is σ s
                        → feed step s (fst (run is σ)) ≡ feed step s (ref (length (fst (run is σ))) (St.logicOf σ) (queue σ))
  ordered-feedback-fold step is σ s = cong (feed step s) (ordered-prefix is σ)

------------------------------------------------------------------------
-- The need conversion, in `Meet`'s terms.

-- What the adapter needs of arrivals, given what its logic needs: nothing of repeats or
-- order; of ending and exit, the logic's own need (`Ordered::Contract` in the prototype).
ordN : M.Needs → M.Needs
ordN ⟦ nu ∣ nc ∣ nf ∣ ne ⟧ = ⟦ mayRepeat ∣ M.any ∣ nf ∣ ne ⟧

-- What it hands its logic, given what arrives.
ordG : M.Contract → M.Contract
ordG ⟪ u ∣ c ∣ f ∣ e ⟫ = ⟪ noRetries ∣ M.cons ∣ f ∣ e ⟫

bot-C : ∀ c → T (M.any M.≤C c)
bot-C M.any       = tt
bot-C M.cons      = tt
bot-C (M.per _ _) = tt

-- THEOREM. The adapter's need is the pullback of the logic's need along `ordG`.
ordered-adjoint : ∀ g n → Sat (ordG g) n ⇔ Sat g (ordN n)
ordered-adjoint ⟪ u ∣ c ∣ f ∣ e ⟫ ⟦ nu ∣ nc ∣ nf ∣ ne ⟧ =
    (λ { (_ , _ , pf , pe) → tt , bot-C c , pf , pe })
  , (λ { (_ , _ , pf , pe) → subst T (sym (M.top-U nu)) tt , subst T (sym (M.top-C nc)) tt , pf , pe })

-- `effects-proto::Arrivals` and `execution::Strict`.
arrivals : M.Contract
arrivals = ⟪ noRetries ∣ M.any ∣ anyEnding ∣ canExitEarlyG ⟫

strict : M.Needs
strict = ⟦ noRetries ∣ M.cons ∣ anyEnding ∣ anyExitN ⟧

-- Order-needing logic on the raw bin is refused ...
arrivals-not-strict : ¬ Sat arrivals strict
arrivals-not-strict (_ , () , _)

-- ... and admitted behind the adapter.
arrivals-ordered-strict : Sat arrivals (ordN strict)
arrivals-ordered-strict = tt , tt , L.⊆-refl , ((λ ()) , (λ ()) , (λ ()))

------------------------------------------------------------------------
-- The exit clause, semantically: stopping where nothing more can change the state.

exit-absorbing : {S A : Set} (step : S → A → S) (s : S) → (∀ x → step s x ≡ s) → ∀ xs → feed step s xs ≡ s
exit-absorbing step s abs []       = refl
exit-absorbing step s abs (x ∷ xs) = trans (cong (λ t → feed step t xs) (abs x)) (exit-absorbing step s abs xs)

-- A consumer that stops after `pre`, in an absorbing state, has the answer of the whole.
early-exit-is-whole : {S A : Set} (step : S → A → S) (s : S) (pre post : List A)
                    → (∀ x → step (feed step s pre) x ≡ feed step s pre)
                    → feed step s (pre ++ post) ≡ feed step s pre
early-exit-is-whole step s pre post abs =
  trans (feed-++ step s pre post) (exit-absorbing step (feed step s pre) abs post)

------------------------------------------------------------------------
-- `first`: the fold behind `first!`. Its exact corner.

firstStep : Maybe ℕ → ℕ → Maybe ℕ
firstStep nothing  x = just x
firstStep (just y) x = just y

first-idempotent : Sq.Laws.Idempotent firstStep
first-idempotent nothing  x = refl
first-idempotent (just y) x = refl

just-inj : {x y : ℕ} → just x ≡ just y → x ≡ y
just-inj refl = refl

one≢two : ¬ (1 ≡ 2)
one≢two ()

first-not-commutes : ¬ Sq.Laws.Commutes firstStep
first-not-commutes comm = one≢two (just-inj (comm nothing 1 2))

-- REFUTATION. No typing of `first` above the list corner is sound: at the bag corner and
-- at the set corner there are two arrival lists the contract calls the same that `first`
-- tells apart. (By `Square.Laws.complete`, blindness would give commutation.)
first-unsound-bag : ¬ Sq.Laws.Blind firstStep once Sq.any
first-unsound-bag b = first-not-commutes (snd (Sq.Laws.complete firstStep once Sq.any b))

first-unsound-set : ¬ Sq.Laws.Blind firstStep again Sq.any
first-unsound-set b = first-not-commutes (snd (Sq.Laws.complete firstStep again Sq.any b))

-- ... and it is sound one step up from the list corner: repeats in place do not matter.
first-sound-stutter : Sq.Laws.Blind firstStep again fixed
first-sound-stutter = Sq.Laws.sound firstStep first-idempotent tt

------------------------------------------------------------------------
-- REFUTATION: with feedback, the adapter is NOT blind to a permutation of the arrivals.
-- Logic: on answer 0 ask request 5; otherwise ask nothing. One request (0) in flight,
-- numbered 0; the follow-up gets number 1.

module PermutedFeedback where
  lstep : ⊤ → ℕ → ⊤ × List ℕ
  lstep _ zero    = tt , 5 ∷ []
  lstep _ (suc _) = tt , []

  open Ordered ⊤ ℕ ℕ lstep id 4

  σ₀ : St
  σ₀ = st tt (number 0 (0 ∷ [])) [] 1

  causal : fst (run (0 ∷ 1 ∷ []) σ₀) ≡ 0 ∷ 5 ∷ []
  causal = refl

  acausal : fst (run (1 ∷ 0 ∷ []) σ₀) ≡ 0 ∷ []
  acausal = refl

  schedules-same-as-bags : (0 ∷ 1 ∷ []) ↭ (1 ∷ 0 ∷ [])
  schedules-same-as-bags = ↭-swap 0 1 ↭-refl

  differ : ¬ (_≡_ {A = List ℕ} (0 ∷ 5 ∷ []) (0 ∷ []))
  differ ()

  permuted-feedback : ¬ (fst (run (0 ∷ 1 ∷ []) σ₀) ≡ fst (run (1 ∷ 0 ∷ []) σ₀))
  permuted-feedback = differ

------------------------------------------------------------------------
-- Logic that keeps asking: the reference run has a first n answers for every n. So the
-- finiteness clause of what the loop gives such logic must contain `never`.

module KeepsAsking where
  lstep : ⊤ → ℕ → ⊤ × List ℕ
  lstep _ t = tt , t ∷ []

  open Ordered ⊤ ℕ ℕ lstep id 4

  echo-endless : ∀ n r → length (ref n tt (r ∷ [])) ≡ n
  echo-endless zero    r = refl
  echo-endless (suc n) r = cong suc (echo-endless n r)

  never-in-any : never L.∈ anyEnding
  never-in-any = tt

  never-not-in-ends-or-stalls : ¬ (never L.∈ endsOrStalls)
  never-not-in-ends-or-stalls ()
