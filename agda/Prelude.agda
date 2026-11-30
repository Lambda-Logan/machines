{-# OPTIONS --without-K --safe #-}

-- The few definitions the files of this directory share. Builtins only, so the
-- transcripts carry no warning from a library.

module Prelude where

open import Agda.Builtin.Equality public using (_≡_; refl)
open import Agda.Builtin.List public using (List; []; _∷_)
open import Agda.Builtin.Nat public using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool public using (Bool; true; false)
open import Agda.Builtin.Sigma public using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit public using (⊤; tt)

infixr 5 _++_
infix  4 _≢_
infixr 2 _×_
infixr 1 _⊎_

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

_≢_ : {A : Set} → A → A → Set
x ≢ y = ¬ (x ≡ y)

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

data Maybe (A : Set) : Set where
  nothing : Maybe A
  just    : A → Maybe A

sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : {A B C : Set} (f : A → B → C) {x x′ : A} {y y′ : B} → x ≡ x′ → y ≡ y′ → f x y ≡ f x′ y′
cong₂ f refl refl = refl

subst : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl p = p

_++_ : {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

++-assoc : {A : Set} (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc []       ys zs = refl
++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

++-[] : {A : Set} (xs : List A) → xs ++ [] ≡ xs
++-[] []       = refl
++-[] (x ∷ xs) = cong (x ∷_) (++-[] xs)

concat : {A : Set} → List (List A) → List A
concat []         = []
concat (xs ∷ xss) = xs ++ concat xss

length : {A : Set} → List A → ℕ
length []       = 0
length (_ ∷ xs) = suc (length xs)

-- The arrivals a stream with no promised order may show: any reordering.
infix 3 _↭_
data _↭_ {A : Set} : List A → List A → Set where
  ↭-refl  : ∀ {xs} → xs ↭ xs
  ↭-prep  : ∀ x {xs ys} → xs ↭ ys → x ∷ xs ↭ x ∷ ys
  ↭-swap  : ∀ x y {xs ys} → xs ↭ ys → x ∷ y ∷ xs ↭ y ∷ x ∷ ys
  ↭-trans : ∀ {xs ys zs} → xs ↭ ys → ys ↭ zs → xs ↭ zs

-- The arrivals a stream that may retry a step in place may show: an item again, right
-- after itself.
infix 3 _⇝_
data _⇝_ {A : Set} : List A → List A → Set where
  ⇝-refl  : ∀ {xs} → xs ⇝ xs
  ⇝-prep  : ∀ x {xs ys} → xs ⇝ ys → x ∷ xs ⇝ x ∷ ys
  ⇝-again : ∀ x {xs ys} → xs ⇝ ys → x ∷ xs ⇝ x ∷ x ∷ ys
  ⇝-trans : ∀ {xs ys zs} → xs ⇝ ys → ys ⇝ zs → xs ⇝ zs
