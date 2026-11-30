{-# OPTIONS --without-K --safe #-}

-- WHAT THE OBJECT IS. A step `S → A → S` extends in exactly one way to an action of the
-- free monoid `List A` on `S`. "Folding from a state the caller already holds" is that
-- action; `fold` (from the unit), `run` (from the first item) and std's `Extend::extend`
-- are the action applied at one point each.
--
--   feed-[] , feed-++   the action laws (a monoid homomorphism List A → (End S)ᵒᵖ)
--   feed-unique         freeness: the step determines the action
--   feed-segments       feeding segments one after another is feeding their concatenation
--                       (restriction of scalars along μ = concat : List (List A) → List A)
--   empty-segment       the segment with no items changes nothing: the unit of `Chained`
--   fold-is-feed        `fold` is `feed` from the unit, then the readout
--   run-is-feed         `run` is `feed` from the freely adjoined unit (`Option`), `nothing`
--   duplicate-resumes   foldl's `duplicate` hands back the fold that continues: the same law
--   prefix-is-duplicate Kmett's `prefix xs = run xs . duplicate`, and what it means
--   continue-is-merge   for a monoid, continuing from `s` is merging `s` with a fresh fold

module Action where

open import Prelude

module _ {S A : Set} (step : S → A → S) where

  -- The state after eating `xs`, starting from `s`.
  feed : S → List A → S
  feed s []       = s
  feed s (x ∷ xs) = feed (step s x) xs

  feed-[] : (s : S) → feed s [] ≡ s
  feed-[] s = refl

  -- Eating `xs` and later `ys` is eating `xs ++ ys`.
  feed-++ : (s : S) (xs ys : List A) → feed s (xs ++ ys) ≡ feed (feed s xs) ys
  feed-++ s []       ys = refl
  feed-++ s (x ∷ xs) ys = feed-++ (step s x) xs ys

  -- Freeness. Anything that eats one item as `step` does, eats nothing as nothing, and
  -- eats `xs ++ ys` as `xs` then `ys`, is `feed`.
  feed-unique : (g : S → List A → S)
              → (∀ s → g s [] ≡ s)
              → (∀ s x → g s (x ∷ []) ≡ step s x)
              → (∀ s xs ys → g s (xs ++ ys) ≡ g (g s xs) ys)
              → ∀ s xs → g s xs ≡ feed s xs
  feed-unique g g[] g1 g++ s []       = g[] s
  feed-unique g g[] g1 g++ s (x ∷ xs) =
    trans (g++ s (x ∷ []) xs)
          (trans (cong (λ t → g t xs) (g1 s x)) (feed-unique g g[] g1 g++ (step s x) xs))

  -- Segments fed in turn.
  feeds : S → List (List A) → S
  feeds s []         = s
  feeds s (xs ∷ xss) = feeds (feed s xs) xss

  -- THE HYPOTHESIS, as far as values go: what a state has been given is the concatenation
  -- of its segments.
  feed-segments : (s : S) (xss : List (List A)) → feeds s xss ≡ feed s (concat xss)
  feed-segments s []         = refl
  feed-segments s (xs ∷ xss) =
    trans (feed-segments (feed s xs) xss) (sym (feed-++ s xs (concat xss)))

  -- A segment with no items is the unit.
  empty-segment : (s : S) (xss : List (List A)) → feeds s ([] ∷ xss) ≡ feeds s xss
  empty-segment s xss = refl

------------------------------------------------------------------------
-- `fold`, `run`: the action at two points.

module Entry {S A B : Set} (step : S → A → S) (done : S → B) where

  -- `Machine::fold`: from the unit.
  fold : S → List A → B
  fold unit xs = done (feed step unit xs)

  fold-is-feed : (unit : S) (xs ys : List A)
               → fold unit (xs ++ ys) ≡ done (feed step (feed step unit xs) ys)
  fold-is-feed unit xs ys = cong done (feed-++ step unit xs ys)

  -- `Machine::fold_wrapped`: the first item makes the state (`first`), so there is no state before
  -- it. `Maybe S` is `S` with a unit freely adjoined, and `run` is `feed` from `nothing`.
  step? : (A → S) → Maybe S → A → Maybe S
  step? first nothing  x = just (first x)
  step? first (just s) x = just (step s x)

  run : (A → S) → List A → Maybe B
  run first []       = nothing
  run first (x ∷ xs) = just (done (feed step (first x) xs))

  read? : Maybe S → Maybe B
  read? nothing  = nothing
  read? (just s) = just (done s)

  feed-just : (first : A → S) (s : S) (xs : List A)
            → feed (step? first) (just s) xs ≡ just (feed step s xs)
  feed-just first s []       = refl
  feed-just first s (x ∷ xs) = feed-just first (step s x) xs

  run-is-feed : (first : A → S) (xs : List A) → run first xs ≡ read? (feed (step? first) nothing xs)
  run-is-feed first []       = refl
  run-is-feed first (x ∷ xs) = sym (cong read? (feed-just first (first x) xs))

  -- When the first item makes what the unit's next step makes (`Machine::fold`'s law),
  -- the two entries agree on every stream with an item.
  run-agrees-with-fold : (first : A → S) (unit : S) → (∀ x → first x ≡ step unit x)
                       → ∀ x xs → run first (x ∷ xs) ≡ just (fold unit (x ∷ xs))
  run-agrees-with-fold first unit law x xs = cong (λ s → just (done (feed step s xs))) (law x)

------------------------------------------------------------------------
-- The comonad on folds. A fold is a step, a start and a readout (Rabkin; foldl's `Fold`).

-- The state's type is a parameter here, not hidden: `duplicate` keeps it, and Agda would
-- otherwise place a fold of folds one universe up.
record Fold (S A B : Set) : Set where
  constructor mk
  field
    step  : S → A → S
    begin : S
    done  : S → B
open Fold

private variable S A B : Set

-- What a fold means: its answer for every input.
⟦_⟧ : Fold S A B → List A → B
⟦ F ⟧ xs = done F (feed (step F) (begin F) xs)

-- foldl:  extract (Fold _ begin done) = done begin
extract : Fold S A B → B
extract F = done F (begin F)

-- foldl:  duplicate (Fold step begin done) = Fold step begin (\x -> Fold step x done)
duplicate : Fold S A B → Fold S A (Fold S A B)
duplicate F = mk (step F) (begin F) (λ x → mk (step F) x (done F))

extract-is-empty : (F : Fold S A B) → extract F ≡ ⟦ F ⟧ []
extract-is-empty F = refl

-- Run `duplicate F` on `xs`: the fold it hands back answers `ys` as `F` answers `xs ++ ys`.
duplicate-resumes : (F : Fold S A B) (xs ys : List A) → ⟦ ⟦ duplicate F ⟧ xs ⟧ ys ≡ ⟦ F ⟧ (xs ++ ys)
duplicate-resumes F xs ys = cong (done F) (sym (feed-++ (step F) (begin F) xs ys))

-- Kmett's `folds`:  prefix s = run s . duplicate   ("Partially apply a Folding to some
-- initial input on the left").
prefix : List A → Fold S A B → Fold S A B
prefix xs F = ⟦ duplicate F ⟧ xs

prefix-is-duplicate : (F : Fold S A B) (xs ys : List A) → ⟦ prefix xs F ⟧ ys ≡ ⟦ F ⟧ (xs ++ ys)
prefix-is-duplicate = duplicate-resumes

-- The comonad laws on meanings: `duplicate` is `f ↦ λ xs ys → f (xs ++ ys)`, so its counit
-- laws are the unit laws of ++ and its coassociativity is the associativity of ++.
counit-left : (F : Fold S A B) (ys : List A) → ⟦ extract (duplicate F) ⟧ ys ≡ ⟦ F ⟧ ys
counit-left F ys = refl

counit-right : (F : Fold S A B) (xs : List A) → extract (⟦ duplicate F ⟧ xs) ≡ ⟦ F ⟧ xs
counit-right F xs = refl

coassoc : (F : Fold S A B) (xs ys zs : List A)
        → ⟦ ⟦ ⟦ duplicate (duplicate F) ⟧ xs ⟧ ys ⟧ zs ≡ ⟦ F ⟧ ((xs ++ ys) ++ zs)
coassoc F xs ys zs =
  trans (duplicate-resumes (⟦ duplicate F ⟧ xs) ys zs)
        (trans (duplicate-resumes F xs (ys ++ zs)) (cong ⟦ F ⟧ (sym (++-assoc xs ys zs))))

------------------------------------------------------------------------
-- Merging is more than continuing. For a monoid whose step is "merge the item's summary",
-- continuing from `s` is merging `s` with the fold of the new items from the unit.

module Monoidal {M A : Set} (_∙_ : M → M → M) (e : M) (inj : A → M)
                (assoc : ∀ x y z → (x ∙ y) ∙ z ≡ x ∙ (y ∙ z))
                (unitˡ : ∀ x → e ∙ x ≡ x) (unitʳ : ∀ x → x ∙ e ≡ x) where

  eat : M → A → M
  eat s x = s ∙ inj x

  continue-is-merge : (s : M) (xs : List A) → feed eat s xs ≡ s ∙ feed eat e xs
  continue-is-merge s []       = sym (unitʳ s)
  continue-is-merge s (x ∷ xs) =
    trans (continue-is-merge (s ∙ inj x) xs)
          (trans (assoc s (inj x) (feed eat e xs))
                 (cong (s ∙_) (trans (cong (_∙ feed eat e xs) (sym (unitˡ (inj x))))
                                     (sym (continue-is-merge (e ∙ inj x) xs)))))

  -- The fold from the unit is a list homomorphism: partial results merge.
  hom : (xs ys : List A) → feed eat e (xs ++ ys) ≡ feed eat e xs ∙ feed eat e ys
  hom xs ys = trans (feed-++ eat e xs ys) (continue-is-merge (feed eat e xs) ys)
