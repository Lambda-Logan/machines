{-# OPTIONS --without-K --safe #-}

-- SORTING, AS A STATE THAT EATS ITEMS.
--
-- `sort` inserts each item in turn into a sorted list (insertion sort over ℕ).
--   insert-commutes        inserting two items gives the same list in either order
--   sorted-is-bag-invariant  so arrivals that are the same bag sort to the same list: the
--                          order sorting gives comes from the items, not the arrival
--                          (`Square.sound` at `once , any`). `iter::Iterator::sorted`,
--                          `collections::Vec::sorted`.
--   sort-keeps-the-bag     and the sorted list is the same bag as the input: an item that
--                          arrived twice is there twice, so whether items repeat is kept.

module Sorted where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Unit using (tt)
open import Square using (Same; same; symm; tran; prep; swap; once; any; feed; _++_;
                          ++-left; ++-[]; shift; equal; module Laws)

data ⊥ : Set where

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

leq : ℕ → ℕ → Bool
leq zero    n       = true
leq (suc m) zero    = false
leq (suc m) (suc n) = leq m n

leq-total : ∀ m n → leq m n ≡ false → leq n m ≡ true
leq-total zero    n       ()
leq-total (suc m) zero    e = refl
leq-total (suc m) (suc n) e = leq-total m n e

leq-antisym : ∀ m n → leq m n ≡ true → leq n m ≡ true → m ≡ n
leq-antisym zero    zero    p q = refl
leq-antisym zero    (suc n) p ()
leq-antisym (suc m) zero    () q
leq-antisym (suc m) (suc n) p q = cong suc (leq-antisym m n p q)

leq-trans : ∀ a b c → leq a b ≡ true → leq b c ≡ true → leq a c ≡ true
leq-trans zero    b       c       p q = refl
leq-trans (suc a) zero    c       () q
leq-trans (suc a) (suc b) zero    p ()
leq-trans (suc a) (suc b) (suc c) p q = leq-trans a b c p q

true≢false : true ≡ false → ⊥
true≢false ()

absurd : {A : Set} → ⊥ → A
absurd ()

sym : {A : Set} {a b : A} → a ≡ b → b ≡ a
sym refl = refl

trans : {A : Set} {a b c : A} → a ≡ b → b ≡ c → a ≡ c
trans refl q = q

if : {A : Set} → Bool → A → A → A
if true  x y = x
if false x y = y

insert : ℕ → List ℕ → List ℕ
insert x []       = x ∷ []
insert x (y ∷ ys) = if (leq x y) (x ∷ y ∷ ys) (y ∷ insert x ys)

sort : List ℕ → List ℕ
sort = feed (λ l x → insert x l) []

-- The cases of `insert x (insert y l)` against `insert y (insert x l)`, by the tests taken.
insert-commutes : ∀ x y l → insert x (insert y l) ≡ insert y (insert x l)
insert-commutes x y [] with leq x y in exy | leq y x in eyx
... | true  | true  = pair-of-equals (leq-antisym x y exy eyx)
  where
    pair-of-equals : x ≡ y → (x ∷ y ∷ []) ≡ (y ∷ x ∷ [])
    pair-of-equals refl = refl
... | true  | false = refl
... | false | true  = refl
... | false | false = absurd (true≢false (trans (sym (leq-total x y exy)) eyx))
insert-commutes x y (z ∷ zs) with leq y z in eyz | leq x z in exz
... | true | true with leq x y in exy | leq y x in eyx
...   | true  | true  = three (leq-antisym x y exy eyx)
  where
    three : x ≡ y → (x ∷ y ∷ z ∷ zs) ≡ (y ∷ x ∷ z ∷ zs)
    three refl = refl
...   | true  | false rewrite eyz = refl
...   | false | true  rewrite exz = refl
...   | false | false = absurd (true≢false (trans (sym (leq-total x y exy)) eyx))
insert-commutes x y (z ∷ zs) | true | false with leq x y in exy
...   | true  = absurd (true≢false (trans (sym (leq-trans x y z exy eyz)) exz))
...   | false rewrite eyz | exz = refl
insert-commutes x y (z ∷ zs) | false | true with leq y x in eyx
...   | true  = absurd (true≢false (trans (sym (leq-trans y x z eyx exz)) eyz))
...   | false rewrite eyz | exz = refl
insert-commutes x y (z ∷ zs) | false | false rewrite eyz | exz =
  cong (z ∷_) (insert-commutes x y zs)

sorted-is-bag-invariant : ∀ {xs ys : List ℕ} → Same once any xs ys → sort xs ≡ sort ys
sorted-is-bag-invariant p = Laws.sound (λ l x → insert x l) tt (λ l x y → insert-commutes y x l) p []

-- `insert x l` is the bag `x ∷ l`.
insert-is-cons : ∀ x l → Same once any (insert x l) (x ∷ l)
insert-is-cons x []       = same
insert-is-cons x (y ∷ ys) with leq x y
... | true  = same
... | false = tran (prep y (insert-is-cons x ys)) (swap y x ys)

sort-from : ∀ l xs → Same once any (feed (λ l x → insert x l) l xs) (xs ++ l)
sort-from l []       = same
sort-from l (x ∷ xs) =
  tran (sort-from (insert x l) xs) (tran (++-left xs (insert-is-cons x l)) (shift x xs l))

sort-keeps-the-bag : ∀ xs → Same once any (sort xs) xs
sort-keeps-the-bag xs = tran (sort-from [] xs) (equal (++-[] xs))
