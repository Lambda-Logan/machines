{-# OPTIONS --without-K --safe #-}

-- Shared definitions. Builtins only, on top of the crate's own `Prelude` (the crate's
-- `agda/Prelude.agda`, put on the include path by `check.sh`).

module Base where

open import Prelude public

infixr 9 _∘_
_∘_ : {A B C : Set} → (B → C) → (A → B) → A → C
(g ∘ f) x = g (f x)

id : {A : Set} → A → A
id x = x

map : {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

map-++ : {A B : Set} (f : A → B) (xs ys : List A) → map f (xs ++ ys) ≡ map f xs ++ map f ys
map-++ f []       ys = refl
map-++ f (x ∷ xs) ys = cong (f x ∷_) (map-++ f xs ys)

length-++ : {A : Set} (xs ys : List A) → length (xs ++ ys) ≡ length xs + length ys
length-++ []       ys = refl
length-++ (x ∷ xs) ys = cong suc (length-++ xs ys)

if_then_else_ : {A : Set} → Bool → A → A → A
if true  then a else b = a
if false then a else b = b

infixr 5 _or_
_or_ : Bool → Bool → Bool
true  or _ = true
false or b = b

or-true : ∀ b → (b or true) ≡ true
or-true true  = refl
or-true false = refl

eqℕ : ℕ → ℕ → Bool
eqℕ zero    zero    = true
eqℕ zero    (suc _) = false
eqℕ (suc _) zero    = false
eqℕ (suc m) (suc n) = eqℕ m n

eqℕ-refl : ∀ n → eqℕ n n ≡ true
eqℕ-refl zero    = refl
eqℕ-refl (suc n) = eqℕ-refl n

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero    b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

+-zero : ∀ a → a + 0 ≡ a
+-zero zero    = refl
+-zero (suc a) = cong suc (+-zero a)

+-suc : ∀ a b → a + suc b ≡ suc (a + b)
+-suc zero    b = refl
+-suc (suc a) b = cong suc (+-suc a b)

+-comm : ∀ a b → a + b ≡ b + a
+-comm zero    b = sym (+-zero b)
+-comm (suc a) b = trans (cong suc (+-comm a b)) (sym (+-suc b a))

infix 4 _∈_
data _∈_ {A : Set} (x : A) : List A → Set where
  here  : ∀ {xs} → x ∈ (x ∷ xs)
  there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)

data All {A : Set} (P : A → Set) : List A → Set where
  []  : All P []
  _∷_ : ∀ {x xs} → P x → All P xs → All P (x ∷ xs)

-- The action of a list of arrivals on a state (the crate's `Square.feed`, restated so that
-- files that do not need `Square` need not import it; `Spine.feed-is-feed` ties the two).
feed : {S A : Set} → (S → A → S) → S → List A → S
feed step s []       = s
feed step s (x ∷ xs) = feed step (step s x) xs

feed-++ : {S A : Set} (step : S → A → S) (s : S) (xs ys : List A)
        → feed step s (xs ++ ys) ≡ feed step (feed step s xs) ys
feed-++ step s []       ys = refl
feed-++ step s (x ∷ xs) ys = feed-++ step (step s x) xs ys
