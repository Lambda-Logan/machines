{-# OPTIONS --without-K --safe #-}

-- SEGMENTS AS FUNCTIONS: the Cayley form of a fold. `Prelude`, `Action` and `Segments` are
-- the neighbouring investigation's files (/tmp/partial/agda), copied here unchanged.
--
-- `machines::Endo` eats updates `S → S`, applied in turn. Its doc cites `Fold.endo-hom`
-- ("every other fold is this one after a `map`"), a lemma that is not in the repository's
-- corpus; it is proved here.
--
--   endo-hom            a fold is `Endo` after `map`: the step, curried the other way
--   endo-unique         ... and the `map` is forced: no other family of updates will do
--   rep-[] , rep-++     `xs ↦ (s ↦ feed s xs)` is a monoid homomorphism List A → (End S)ᵒᵖ
--   from-to , to-from   steps and such homomorphisms are the same data (currying): the
--                       action and its Cayley form are one object written two ways
--   dlist-faithful      for a list acting on itself the homomorphism is injective
--                       (difference lists) ...
--   total-not-faithful  ... for a state in general it is not: it forgets what the state
--                       cannot see
--   kernel-++ , kernel-largest
--                       what it forgets is a congruence, and every relation the state is
--                       blind to lies inside it: the state's weakest contract IS the kernel
--                       of its Cayley homomorphism
--   family-is-step      an `Endo` restricted to a NAMED family of updates is a step whose
--                       items are the names (defunctionalisation): `MutatedBy<Name>`
--   commuting-family , idempotent-family
--                       ... and the weaker contracts are stated there, on the names
--   closures-see-order , closures-see-retries
--                       arbitrary updates need the strongest contract

module Cayley where

open import Prelude
open import Action using (feed; feed-++; feed-unique)
open import Segments using (module Laws; total; total-commutes)

map : {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

-- `machines::Endo`: the state after applying the updates in turn. It is a fold like any
-- other; its step applies its item.
apply : {S : Set} → S → List (S → S) → S
apply = feed (λ s f → f s)

------------------------------------------------------------------------
-- Every fold is `Endo` after a `map`.

module _ {S A : Set} (step : S → A → S) where

  -- The update an item is.
  eats : A → S → S
  eats x s = step s x

  endo-hom : (s : S) (xs : List A) → feed step s xs ≡ apply s (map eats xs)
  endo-hom s []       = refl
  endo-hom s (x ∷ xs) = endo-hom (step s x) xs

  -- The family of updates is forced.
  endo-unique : (u : A → S → S) → (∀ s xs → feed step s xs ≡ apply s (map u xs))
              → ∀ x s → u x s ≡ step s x
  endo-unique u same x s = sym (same s (x ∷ []))

  -- The Cayley form: a whole segment as one update.
  rep : List A → S → S
  rep xs s = feed step s xs

  rep-[] : (s : S) → rep [] s ≡ s
  rep-[] s = refl

  -- Composition in the order of arrival: (End S)ᵒᵖ.
  rep-++ : (xs ys : List A) (s : S) → rep (xs ++ ys) s ≡ rep ys (rep xs s)
  rep-++ xs ys s = feed-++ step s xs ys

------------------------------------------------------------------------
-- Steps and homomorphisms into End S are the same data.

record Hom (S A : Set) : Set where
  field
    h    : List A → S → S
    h-[] : ∀ s → h [] s ≡ s
    h-++ : ∀ xs ys s → h (xs ++ ys) s ≡ h ys (h xs s)
open Hom

module _ {S A : Set} where

  toHom : (S → A → S) → Hom S A
  toHom step = record { h = rep step ; h-[] = rep-[] step ; h-++ = rep-++ step }

  fromHom : Hom S A → S → A → S
  fromHom H s x = h H (x ∷ []) s

  from-to : (step : S → A → S) (s : S) (x : A) → fromHom (toHom step) s x ≡ step s x
  from-to step s x = refl

  to-from : (H : Hom S A) (xs : List A) (s : S) → h (toHom (fromHom H)) xs s ≡ h H xs s
  to-from H xs s =
    sym (feed-unique (fromHom H) (λ s xs → h H xs s) (h-[] H) (λ s x → refl)
                     (λ s xs ys → h-++ H xs ys s) s xs)

------------------------------------------------------------------------
-- Faithful or not.

-- A list eating its own items at the back: difference lists.
snoc : {A : Set} → List A → A → List A
snoc xs x = xs ++ (x ∷ [])

feed-snoc : {A : Set} (s xs : List A) → feed snoc s xs ≡ s ++ xs
feed-snoc s []       = sym (++-[] s)
feed-snoc s (x ∷ xs) = trans (feed-snoc (snoc s x) xs) (++-assoc s (x ∷ []) xs)

dlist-faithful : {A : Set} (xs ys : List A) → (∀ s → rep snoc xs s ≡ rep snoc ys s) → xs ≡ ys
dlist-faithful xs ys same = trans (sym (feed-snoc [] xs)) (trans (same []) (feed-snoc [] ys))

-- A total gives 1, 2 and 2, 1 the same update.
total-not-faithful : (∀ s → rep total (1 ∷ 2 ∷ []) s ≡ rep total (2 ∷ 1 ∷ []) s)
                   × ((1 ∷ 2 ∷ []) ≢ (2 ∷ 1 ∷ []))
total-not-faithful = (λ s → total-commutes s 1 2) , λ ()

------------------------------------------------------------------------
-- What the homomorphism forgets is the state's contract.

module Kernel {S A : Set} (step : S → A → S) where

  -- Two arrivals the state cannot tell apart, whatever state it is in.
  _≈_ : List A → List A → Set
  xs ≈ ys = ∀ s → feed step s xs ≡ feed step s ys

  -- It is kept by ++, so a check of each segment is a check of the whole
  -- (`Segments.Lemma.segments-within-whole` applies to it).
  kernel-++ : ∀ {xs xs′ ys ys′} → xs ≈ xs′ → ys ≈ ys′ → (xs ++ ys) ≈ (xs′ ++ ys′)
  kernel-++ {xs} {xs′} {ys} {ys′} p q s =
    trans (feed-++ step s xs ys)
          (trans (cong (λ t → feed step t ys) (p s))
                 (trans (q (feed step s xs′)) (sym (feed-++ step s xs′ ys′))))

  -- Every relation the state is blind to (`Segments.Lemma.Blind`) lies inside it.
  kernel-largest : (R : List A → List A → Set)
                 → (∀ s {xs ys} → R xs ys → feed step s xs ≡ feed step s ys)
                 → ∀ {xs ys} → R xs ys → xs ≈ ys
  kernel-largest R blind r s = blind s r

------------------------------------------------------------------------
-- `Endo` at a weaker contract is a state that eats names of updates.

module Family {S I : Set} (u : I → S → S) where

  as-step : S → I → S
  as-step s i = u i s

  family-is-step : (s : S) (is : List I) → apply s (map u is) ≡ feed as-step s is
  family-is-step s []       = refl
  family-is-step s (i ∷ is) = family-is-step (u i s) is

  -- A family whose members commute takes its updates in any order.
  commuting-family : (∀ i j s → u i (u j s) ≡ u j (u i s))
                   → ∀ s {is js} → is ↭ js → apply s (map u is) ≡ apply s (map u js)
  commuting-family comm s {is} {js} p =
    trans (family-is-step s is)
          (trans (Laws.blind-to-order as-step (λ s i j → comm j i s) s p)
                 (sym (family-is-step s js)))

  -- A family whose members are idempotent takes an update again right after itself.
  idempotent-family : (∀ i s → u i (u i s) ≡ u i s)
                    → ∀ s {is js} → is ⇝ js → apply s (map u is) ≡ apply s (map u js)
  idempotent-family idem s {is} {js} p =
    trans (family-is-step s is)
          (trans (Laws.blind-to-retry as-step (λ s i → idem i s) s p)
                 (sym (family-is-step s js)))

-- Updates of no stated family: the order shows, and so does a repeat.
inc dbl : ℕ → ℕ
inc n = suc n
dbl n = n + n

closures-see-order : apply 1 (inc ∷ dbl ∷ []) ≢ apply 1 (dbl ∷ inc ∷ [])
closures-see-order ()

closures-see-retries : apply 0 (inc ∷ inc ∷ []) ≢ apply 0 (inc ∷ [])
closures-see-retries ()
