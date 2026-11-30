{-# OPTIONS --without-K --safe #-}

-- CAN EVERY FOLD FROM A HELD STATE BE ONE FOLD OVER ONE CHAINED STREAM?
--
-- Three ways to give a state its segments, and the law that makes them one:
--   three-forms         in turn (a call per segment)  =  `Endo` over the segments read as
--                       updates  =  one fold over the segments flattened
--
-- When the segments are the ITEMS OF A STREAM, the stream's own contract can be checked,
-- and the rule of `execution::Flattened` (argued in the source, not proved) holds:
--   flattened-any-order segments that arrive in any order: a state whose steps commute
--                       cannot tell
--   block-retry , flattened-retry
--                       a segment delivered again right after itself: a state whose steps
--                       commute and are idempotent cannot tell
--   block-retry-needs-order
--                       ... and idempotent steps alone do not suffice: a repeated block
--                       moves items (`execution::RetryBlocks`)
--
-- Where no chained stream exists, though every segment is in the caller's hands:
--   feedback-is-no-chain   the next segment is computed from the state (a worklist, a
--                          relaxation): no stream fixed in advance gives the same fold
--   feedback-is-an-update  ... yet it is one update: updates can read the state, items cannot
--   reset-absorbs          a state cleared for reuse (a search cache): what came before a
--                          reset cannot be seen, so the calls are separate folds, not one
--   no-reset-item          ... and no stream of items is a reset for a total
--
-- Fallible updates:
--   try-endo-hom        a fold that stops at the first refusal is the fallible `Endo` after
--                       a `map`

module Updates where

open import Prelude
open import Action using (feed; feeds; feed-++; feed-segments)
open import Segments using (module Laws; module AtNeeds; ↭-++; ↭-++ˡ; total)
open import Cayley using (map; apply; rep)
open import Agda.Builtin.Nat using (_==_)

------------------------------------------------------------------------
-- The three forms.

module _ {S A : Set} (step : S → A → S) where

  -- A call per segment is `Endo` over the segments as updates.
  segments-are-updates : (s : S) (xss : List (List A))
                       → feeds step s xss ≡ apply s (map (rep step) xss)
  segments-are-updates s []         = refl
  segments-are-updates s (xs ∷ xss) = segments-are-updates (feed step s xs) xss

  three-forms : (s : S) (xss : List (List A))
              → (feeds step s xss ≡ apply s (map (rep step) xss))
              × (apply s (map (rep step) xss) ≡ feed step s (concat xss))
  three-forms s xss =
    segments-are-updates s xss ,
    trans (sym (segments-are-updates s xss)) (feed-segments step s xss)

------------------------------------------------------------------------
-- `Flattened`: the segments are the items of a stream.

≡→↭ : {A : Set} {xs ys : List A} → xs ≡ ys → xs ↭ ys
≡→↭ refl = ↭-refl

-- Segments in another order flatten to the items in another order.
concat-↭ : {A : Set} {xss yss : List (List A)} → xss ↭ yss → concat xss ↭ concat yss
concat-↭ ↭-refl                        = ↭-refl
concat-↭ (↭-prep xs p)                 = ↭-++ˡ xs (concat-↭ p)
concat-↭ {A} (↭-swap xs ys {xss} {yss} p) =
  ↭-trans (≡→↭ (sym (++-assoc xs ys (concat xss))))
          (↭-trans (↭-++ (++-comm xs ys) (concat-↭ p))
                   (≡→↭ (++-assoc ys xs (concat yss))))
  where open AtNeeds {S = ⊤} {A = A} (λ _ _ → tt) using (++-comm)
concat-↭ (↭-trans p q)                 = ↭-trans (concat-↭ p) (concat-↭ q)

module Flattened {S A : Set} (step : S → A → S) where
  open Laws step

  -- CONSISTENCY. The outer stream promises no order: enough for a state whose steps commute.
  flattened-any-order : Commutes → ∀ s {xss yss} → xss ↭ yss
                      → feed step s (concat xss) ≡ feed step s (concat yss)
  flattened-any-order c s p = blind-to-order c s (concat-↭ p)

  -- An item moves to the end of a segment when steps commute.
  to-the-end : Commutes → ∀ s x xs → feed step (step s x) xs ≡ step (feed step s xs) x
  to-the-end c s x []       = refl
  to-the-end c s x (y ∷ xs) =
    trans (cong (λ t → feed step t xs) (c s x y)) (to-the-end c (step s y) x xs)

  -- UNIQUENESS. A whole segment again, right after itself.
  block-retry : Commutes → Idempotent → ∀ s xs → feed step (feed step s xs) xs ≡ feed step s xs
  block-retry c i s []       = refl
  block-retry c i s (x ∷ xs) =
    trans (cong (λ t → feed step t xs) (sym (to-the-end c (step s x) x xs)))
          (trans (cong (λ t → feed step (feed step t xs) xs) (i s x))
                 (block-retry c i (step s x) xs))

  -- The outer stream may retry a step in place: its whole segment arrives again.
  flattened-retry : Commutes → Idempotent → ∀ s {xss yss} → xss ⇝ yss
                  → feed step s (concat xss) ≡ feed step s (concat yss)
  flattened-retry c i s ⇝-refl = refl
  flattened-retry c i s (⇝-prep xs {xss} {yss} p) =
    trans (feed-++ step s xs (concat xss))
          (trans (flattened-retry c i (feed step s xs) p) (sym (feed-++ step s xs (concat yss))))
  flattened-retry c i s (⇝-again xs {xss} {yss} p) =
    trans (feed-++ step s xs (concat xss))
          (trans (flattened-retry c i (feed step s xs) p)
                 (trans (cong (λ t → feed step t (concat yss)) (sym (block-retry c i s xs)))
                        (trans (sym (feed-++ step (feed step s xs) xs (concat yss)))
                               (sym (feed-++ step s xs (xs ++ concat yss))))))
  flattened-retry c i s (⇝-trans p q) = trans (flattened-retry c i s p) (flattened-retry c i s q)

-- Idempotent steps are not enough for a repeated block. The state counts how often the
-- item changes: an item again right after itself changes nothing, so it takes retries in
-- place; it needs an order.
pick : Bool → ℕ → ℕ → ℕ → ℕ × ℕ
pick true  c l x = c , l
pick false c l x = suc c , x

changes : ℕ × ℕ → ℕ → ℕ × ℕ
changes (c , l) x = pick (x == l) c l x

==-refl : ∀ n → (n == n) ≡ true
==-refl zero    = refl
==-refl (suc n) = ==-refl n

changes-idempotent : Laws.Idempotent changes
changes-idempotent (c , l) x = go (x == l) refl
  where
  go : ∀ b → (x == l) ≡ b → changes (pick (x == l) c l x) x ≡ pick (x == l) c l x
  go true  eq = cong (λ b → changes (pick b c l x) x) eq
  go false eq = trans (cong (λ b → changes (pick b c l x) x) eq)
                      (trans (cong (λ b → pick b (suc c) x x) (==-refl x))
                             (sym (cong (λ b → pick b c l x) eq)))

block-retry-needs-order :
  feed changes (feed changes (0 , 0) (1 ∷ 2 ∷ [])) (1 ∷ 2 ∷ []) ≢ feed changes (0 , 0) (1 ∷ 2 ∷ [])
block-retry-needs-order ()

------------------------------------------------------------------------
-- Feedback: the next segment is read off the state.

total-suc : (s : ℕ) (ys : List ℕ) → feed total (suc s) ys ≡ suc (feed total s ys)
total-suc s []       = refl
total-suc s (y ∷ ys) = total-suc (s + y) ys

-- The state is fed itself: a doubling. No stream chosen before the state is known does it.
itself : ℕ → List ℕ
itself s = s ∷ []

feedback-is-no-chain : ¬ (Σ (List ℕ) (λ ys → ∀ s → feed total s (itself s) ≡ feed total s ys))
feedback-is-no-chain (ys , same) = absurd (trans at-one (cong suc (sym at-zero)))
  where
  at-zero : 0 ≡ feed total 0 ys
  at-zero = same 0
  at-one : 2 ≡ suc (feed total 0 ys)
  at-one = trans (same 1) (total-suc 0 ys)
  absurd : 2 ≢ 1
  absurd ()

-- It is one update, and `Endo` applies it like any other.
feedback-is-an-update : (s : ℕ) (fs : List (ℕ → ℕ))
                      → apply s ((λ t → feed total t (itself t)) ∷ fs) ≡ apply (s + s) fs
feedback-is-an-update s fs = refl

------------------------------------------------------------------------
-- Reuse: a reset between two folds.

module _ {S : Set} where

  apply-++ : (s : S) (fs gs : List (S → S)) → apply s (fs ++ gs) ≡ apply (apply s fs) gs
  apply-++ s fs gs = feed-++ (λ s f → f s) s fs gs

  -- Whatever was done before a reset cannot be seen after it.
  reset-absorbs : (u : S) (s : S) (fs gs : List (S → S))
                → apply s (fs ++ ((λ _ → u) ∷ gs)) ≡ apply u gs
  reset-absorbs u s fs gs = apply-++ s fs ((λ _ → u) ∷ gs)

-- A total has no item, and no stream of items, that resets it.
no-reset-item : ¬ (Σ (List ℕ) (λ ys → ∀ s → feed total s ys ≡ 0))
no-reset-item (ys , resets) = absurd (trans (sym (resets 1)) (total-suc 0 ys))
  where
  absurd : ∀ {n} → 0 ≢ suc n
  absurd ()

------------------------------------------------------------------------
-- Fallible updates. The state is borrowed, so it is still there after a refusal.

module Try {S A E : Set} where

  try-feed : (S → A → S × Maybe E) → S → List A → S × Maybe E
  try-feed step s []       = s , nothing
  try-feed step s (x ∷ xs) with step s x
  ... | s′ , nothing = try-feed step s′ xs
  ... | s′ , just e  = s′ , just e

module _ {S A E : Set} (step : S → A → S × Maybe E) where
  open Try

  -- `try_fold` is the fallible `Endo` after a `map`.
  try-endo-hom : (s : S) (xs : List A)
               → try-feed step s xs ≡ try-feed (λ s f → f s) s (map (λ x s → step s x) xs)
  try-endo-hom s []       = refl
  try-endo-hom s (x ∷ xs) with step s x
  ... | s′ , nothing = try-endo-hom s′ xs
  ... | s′ , just e  = refl
