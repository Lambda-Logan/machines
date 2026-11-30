{-# OPTIONS --without-K --safe #-}

-- THE FALLIBLE STATE (`TryMutatedBy`): `try_eat` may refuse an item. Feeding stops at
-- the first refusal, and the caller still holds the state.
--
--   stops-at-a-prefix   after a refusal the state is the fold of the items before the
--                       refused one, GIVEN the law that a refused item leaves the state
--                       as it was. So the state is a prefix's answer: an early exit.
--   no-refusal-is-feed  with no refusal, `try_feed` is `feed`.
--   kept-prefix-sees-order
--                       the bound: a state whose steps commute, fed the same items in two
--                       orders. Without a refusal the answers agree; with one, the states
--                       the caller is left holding differ. So a state that survives a
--                       refusal needs a consistent order even when its total does not:
--                       "stop at the first error" has a first only in an order.

module TryFeed where

open import Prelude
open import Action using (feed; feed-++)

module _ {S A E : Set} (try : S → A → E ⊎ S) where

  -- Feed until an item is refused: the state left, and the refusal if any.
  try-feed : S → List A → S × Maybe E
  try-feed s []       = s , nothing
  try-feed s (x ∷ xs) with try s x
  ... | inl e  = s , just e
  ... | inr s′ = try-feed s′ xs

  -- The infallible part of the step: a refused item changes nothing (the law).
  eat : S → A → S
  eat s x with try s x
  ... | inl _  = s
  ... | inr s′ = s′

  -- The state left is the fold of a prefix; nothing after the refused item was eaten.
  stops-at-a-prefix : ∀ s xs → Σ (List A) λ ps → Σ (List A) λ rest →
                      (xs ≡ ps ++ rest) × (fst (try-feed s xs) ≡ feed eat s ps)
  stops-at-a-prefix s []       = [] , [] , refl , refl
  stops-at-a-prefix s (x ∷ xs) with try s x in eq
  ... | inl e  = [] , x ∷ xs , refl , refl
  ... | inr s′ with stops-at-a-prefix s′ xs
  ...   | ps , rest , split , left =
          x ∷ ps , rest , cong (x ∷_) split , trans left (cong (λ t → feed eat t ps) (sym (eat-ok eq)))
    where
    eat-ok : try s x ≡ inr s′ → eat s x ≡ s′
    eat-ok p with try s x
    eat-ok refl | inr _ = refl

  no-refusal-is-feed : ∀ s xs → snd (try-feed s xs) ≡ nothing → fst (try-feed s xs) ≡ feed eat s xs
  no-refusal-is-feed s []       _ = refl
  no-refusal-is-feed s (x ∷ xs) p with try s x
  no-refusal-is-feed s (x ∷ xs) () | inl e
  ... | inr s′ = no-refusal-is-feed s′ xs p

------------------------------------------------------------------------
-- The bound: a total that refuses zero.

total? : ℕ → ℕ → ⊤ ⊎ ℕ
total? n zero    = inl tt
total? n (suc x) = inr (n + suc x)

kept-prefix-sees-order :
    ((1 ∷ 0 ∷ 2 ∷ []) ↭ (2 ∷ 0 ∷ 1 ∷ []))
  × (fst (try-feed total? 0 (1 ∷ 0 ∷ 2 ∷ [])) ≢ fst (try-feed total? 0 (2 ∷ 0 ∷ 1 ∷ [])))
kept-prefix-sees-order =
  ↭-trans (↭-swap 1 0 ↭-refl) (↭-trans (↭-prep 0 (↭-swap 1 2 ↭-refl)) (↭-swap 0 2 ↭-refl)) , λ ()
