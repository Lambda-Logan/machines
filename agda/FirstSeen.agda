{-# OPTIONS --without-K --safe #-}

-- NUMBERING BY FIRST OCCURRENCE (`machines::FirstSeen`).
--
-- The state is the table of items seen, in the order first seen; an item's number is its
-- place in the table, and an item not yet seen is added at the end.
--   ids-replay   an item eaten again right after itself gets the number it got the first
--                time, and leaves the table as it was: the step is idempotent, so a retry
--                in place cannot be seen (`Square.exact` at `again`). So `FirstSeen` may
--                take a stream that may repeat.

module FirstSeen where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

infixr 5 _++_

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

data ⊥ : Set where

absurd : {A : Set} → ⊥ → A
absurd ()

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

_++_ : {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

length : {A : Set} → List A → ℕ
length []       = 0
length (x ∷ xs) = suc (length xs)

if : {A : Set} → Bool → A → A → A
if true  x y = x
if false x y = y

after : (ℕ → ℕ) → Maybe ℕ → Maybe ℕ
after f (just i) = just (f i)
after f nothing  = nothing

==-refl : ∀ x → (x == x) ≡ true
==-refl zero    = refl
==-refl (suc x) = ==-refl x

-- Where `x` is in the table.
find : ℕ → List ℕ → Maybe ℕ
find x []       = nothing
find x (y ∷ ys) = if (x == y) (just 0) (after suc (find x ys))

-- One step: the table after `x`, and `x`'s number.
seen : Maybe ℕ → List ℕ → ℕ → List ℕ × ℕ
seen (just i) t x = t , i
seen nothing  t x = t ++ (x ∷ []) , length t

see : List ℕ → ℕ → List ℕ × ℕ
see t x = seen (find x t) t x

just≢nothing : {i : ℕ} → just i ≡ nothing → ⊥
just≢nothing ()

after-nothing : ∀ m → after suc m ≡ nothing → m ≡ nothing
after-nothing nothing  e = refl
after-nothing (just i) ()

-- An item not in the table is found at the end once added.
find-added : ∀ x t → find x t ≡ nothing → find x (t ++ x ∷ []) ≡ just (length t)
find-added x []      e rewrite ==-refl x = refl
find-added x (y ∷ t) e with x == y
... | true  = absurd (just≢nothing e)
... | false = cong (after suc) (find-added x t (after-nothing (find x t) e))

ids-replay : ∀ t x → see (fst (see t x)) x ≡ see t x
ids-replay t x with find x t in e
... | just i  rewrite e = refl
... | nothing rewrite find-added x t e = refl
