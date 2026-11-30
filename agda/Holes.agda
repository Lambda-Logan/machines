{-# OPTIONS --safe --without-K #-}

-- CONTAINERS WITH HOLES: one object behind `data::MapFn`, `cata::Hole`/`Holes` and slots.
--
-- A container is shapes and, for each shape, positions (Abbott, Altenkirch, Ghani). Its
-- extension at X is a shape with an X at each position.
--
--   map-shape         mapping keeps the shape: `Holes::map_ref`'s "shape" law is a `refl`.
--   map-id, map-∘     the functor laws, pointwise.
--   unzip-is-two-maps `Hole::unzip_with` is the two maps of the projections, in one pass.
--   write-shape       a write at a position keeps the shape (a `refl`); it needs equality
--                     of positions to be decidable: positions must be NAMES.
--   write-here, write-elsewhere
--                     the written position reads the new value; every other reads the old.
--
-- The traversal (`map_ref_until`), at the list shape, in the effect "stop with a B". The
-- state that `map_ref_until_with` threads through the calls is not modelled here:
--   never-stops-is-map   a function that never stops traverses as `map`
--                        (`Holes`' try/plain coherence; "traverse in the identity is map").
--   stops-at-first       the answer is the first stop: later items are not consulted.

module Holes where

open import Data.Nat using (ℕ; zero; suc)
open import Data.Fin using (Fin; zero; suc)
open import Data.List using (List; []; _∷_; map)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong)

record Container : Set₁ where
  constructor _◁_
  field
    Shape : Set
    Pos   : Shape → Set
open Container

-- the extension: a shape, and a value at each of its positions
⟦_⟧ : Container → Set → Set
⟦ C ⟧ X = Σ (Shape C) (λ s → Pos C s → X)

shape : {C : Container} {X : Set} → ⟦ C ⟧ X → Shape C
shape = proj₁

at : {C : Container} {X : Set} (c : ⟦ C ⟧ X) → Pos C (shape c) → X
at = proj₂

fmap : {C : Container} {X Y : Set} → (X → Y) → ⟦ C ⟧ X → ⟦ C ⟧ Y
fmap f (s , v) = s , (λ p → f (v p))

map-shape : {C : Container} {X Y : Set} (f : X → Y) (c : ⟦ C ⟧ X) → shape (fmap f c) ≡ shape c
map-shape f c = refl

map-id : {C : Container} {X : Set} (c : ⟦ C ⟧ X) → fmap (λ x → x) c ≡ c
map-id c = refl

map-∘ : {C : Container} {X Y Z : Set} (g : Y → Z) (f : X → Y) (c : ⟦ C ⟧ X) →
        fmap g (fmap f c) ≡ fmap (λ x → g (f x)) c
map-∘ g f c = refl

unzip : {C : Container} {X Y : Set} → ⟦ C ⟧ (X × Y) → ⟦ C ⟧ X × ⟦ C ⟧ Y
unzip (s , v) = (s , (λ p → proj₁ (v p))) , (s , (λ p → proj₂ (v p)))

unzip-is-two-maps : {C : Container} {X Y : Set} (c : ⟦ C ⟧ (X × Y)) →
                    unzip c ≡ (fmap proj₁ c , fmap proj₂ c)
unzip-is-two-maps c = refl

-- writing at a position: positions must be comparable
module Write (C : Container) (_≟_ : ∀ {s} (p q : Pos C s) → Dec (p ≡ q)) where

  write : {X : Set} (c : ⟦ C ⟧ X) → Pos C (shape c) → X → ⟦ C ⟧ X
  write (s , v) p x = s , pick
    module W where
      pick : Pos C s → _
      pick q with p ≟ q
      ... | yes _ = x
      ... | no  _ = v q

  write-shape : {X : Set} (c : ⟦ C ⟧ X) (p : Pos C (shape c)) (x : X) →
                shape (write c p x) ≡ shape c
  write-shape c p x = refl

  write-here : {X : Set} (c : ⟦ C ⟧ X) (p : Pos C (shape c)) (x : X) → at (write c p x) p ≡ x
  write-here (s , v) p x with p ≟ p
  ... | yes _  = refl
  ... | no p≢p = ⊥-elim (p≢p refl)

  write-elsewhere : {X : Set} (c : ⟦ C ⟧ X) (p q : Pos C (shape c)) (x : X) → p ≢ q →
                    at (write c p x) q ≡ at c q
  write-elsewhere (s , v) p q x p≢q with p ≟ q
  ... | yes p≡q = ⊥-elim (p≢q p≡q)
  ... | no  _   = refl

-- the list is the container of shapes ℕ and positions Fin n; slots of length n are its
-- extension at the one shape n.
ListC : Container
ListC = ℕ ◁ Fin

-- ---------------------------------------------------------------- the traversal, on lists

-- stop with a B, or go on with a Y
Flow : Set → Set → Set
Flow B Y = B ⊎ Y

until : {X Y B : Set} → (X → Flow B Y) → List X → Flow B (List Y)
until f []       = inj₂ []
until f (x ∷ xs) with f x
... | inj₁ b = inj₁ b
... | inj₂ y with until f xs
...   | inj₁ b  = inj₁ b
...   | inj₂ ys = inj₂ (y ∷ ys)

never-stops-is-map : {X Y B : Set} (f : X → Y) (xs : List X) →
                     until {B = B} (λ x → inj₂ (f x)) xs ≡ inj₂ (map f xs)
never-stops-is-map f []       = refl
never-stops-is-map {B = B} f (x ∷ xs) rewrite never-stops-is-map {B = B} f xs = refl

-- the first stop is the answer, whatever comes after it
stops-at-first : {X Y B : Set} (f : X → Flow B Y) (x : X) (b : B) (xs zs : List X) →
                 f x ≡ inj₁ b → until f (x ∷ xs) ≡ until f (x ∷ zs)
stops-at-first f x b xs zs eq rewrite eq = refl
