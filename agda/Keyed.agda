{-# OPTIONS --without-K --safe #-}

-- STREAMS OF PAIRS: WHAT IS SAID PER KEY.
--
-- A stream of pairs (k , a) is read per key: `proj k xs` is the items of key k, in the order
-- they came. `PerKey xs ys` says two arrivals agree within every key, whatever happened
-- across keys: the sameness `Per<AnyOrder, ConsistentOrder>` allows.
--
--   key-order-irrelevant  a map of states (each key's items stepped into that key's state)
--                         sees only each key's items, so arrivals that agree per key give the
--                         same map: `collections::BTreeMap` as a state, `execution::Keyed`.
--   map-values-keeps      changing values and keeping keys keeps agreement per key:
--                         `machines::Values`, `machines::KeepsKeys`.
--   rekey-demotes         changing keys does not: two arrivals that agree per key can
--                         disagree once every key is sent to one (`execution::AfterRekey`).
--   merge-any             every interleaving of two streams, each item keyed by its side,
--                         agrees per key with every other: each side's order survives, and
--                         nothing across sides (`merge-any-order`): `execution::Merged`.
--   number-resp           numbering items within their key gives numbers that agree per key
--                         whenever the arrivals do: `machines::PerKey`.

module Keyed where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

infixr 2 _×_

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

map : {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

feed : {S A : Set} → (S → A → S) → S → List A → S
feed step s []       = s
feed step s (x ∷ xs) = feed step (step s x) xs

==-sound : ∀ j k → (j == k) ≡ true → j ≡ k
==-sound zero    zero    e = refl
==-sound (suc j) (suc k) e = cong suc (==-sound j k e)
==-sound zero    (suc k) ()
==-sound (suc j) zero    ()

-- An item kept or not, by a test already taken.
pick : {A : Set} → Bool → A → List A → List A
pick true  a as = a ∷ as
pick false a as = as

-- One of two values, by a test already taken.
at : {S : Set} → Bool → S → S → S
at true  new old = new
at false new old = old

-- The items of key k, in the order they came.
proj : {A : Set} → ℕ → List (ℕ × A) → List A
proj k []             = []
proj k ((j , a) ∷ xs) = pick (k == j) a (proj k xs)

PerKey : {A : Set} → List (ℕ × A) → List (ℕ × A) → Set
PerKey xs ys = ∀ k → proj k xs ≡ proj k ys

------------------------------------------------------------------------
-- A map of states.

module MapOfStates {S A : Set} (step : S → A → S) where

  -- Key k's item steps key k's state; every other key's state is as it was.
  put : (ℕ → S) → ℕ × A → (ℕ → S)
  put f (k , a) j = at (j == k) (step (f j) a) (f j)

  step-pick : ∀ b s a as → feed step (at b (step s a) s) as ≡ feed step s (pick b a as)
  step-pick true  s a as = refl
  step-pick false s a as = refl

  -- Each key's state is its own items, stepped in turn.
  at-key : ∀ xs f j → feed put f xs j ≡ feed step (f j) (proj j xs)
  at-key []             f j = refl
  at-key ((k , a) ∷ xs) f j =
    trans (at-key xs (put f (k , a)) j) (step-pick (j == k) (f j) a (proj j xs))

  key-order-irrelevant : ∀ {xs ys} → PerKey xs ys → ∀ f j → feed put f xs j ≡ feed put f ys j
  key-order-irrelevant {xs} {ys} p f j =
    trans (at-key xs f j) (trans (cong (feed step (f j)) (p j)) (sym (at-key ys f j)))

------------------------------------------------------------------------
-- Values changed, keys kept.

mapv : {A B : Set} → (A → B) → List (ℕ × A) → List (ℕ × B)
mapv f = map (λ p → fst p , f (snd p))

pick-map : {A B : Set} (b : Bool) (f : A → B) (a : A) (as : List A) (bs : List B)
         → bs ≡ map f as → pick b (f a) bs ≡ map f (pick b a as)
pick-map true  f a as bs e = cong (f a ∷_) e
pick-map false f a as bs e = e

proj-mapv : {A B : Set} (f : A → B) (k : ℕ) (xs : List (ℕ × A))
          → proj k (mapv f xs) ≡ map f (proj k xs)
proj-mapv f k []             = refl
proj-mapv f k ((j , a) ∷ xs) =
  pick-map (k == j) f a (proj k xs) (proj k (mapv f xs)) (proj-mapv f k xs)

map-values-keeps : {A B : Set} (f : A → B) {xs ys : List (ℕ × A)}
                 → PerKey xs ys → PerKey (mapv f xs) (mapv f ys)
map-values-keeps f {xs} {ys} p k =
  trans (proj-mapv f k xs) (trans (cong (map f) (p k)) (sym (proj-mapv f k ys)))

------------------------------------------------------------------------
-- Keys changed.

rekey : {A : Set} → (ℕ → ℕ) → List (ℕ × A) → List (ℕ × A)
rekey g = map (λ p → g (fst p) , snd p)

ex₁ ex₂ : List (ℕ × ℕ)
ex₁ = (0 , 1) ∷ (1 , 2) ∷ []
ex₂ = (1 , 2) ∷ (0 , 1) ∷ []

ex-per-key : PerKey ex₁ ex₂
ex-per-key zero          = refl
ex-per-key (suc zero)    = refl
ex-per-key (suc (suc k)) = refl

one-two : ¬ ((1 ∷ 2 ∷ []) ≡ (2 ∷ 1 ∷ []))
one-two ()

-- What was consistent within each old key is not within the new one.
rekey-demotes : PerKey ex₁ ex₂ × ¬ PerKey (rekey (λ _ → 0) ex₁) (rekey (λ _ → 0) ex₂)
rekey-demotes = ex-per-key , λ p → one-two (p 0)

------------------------------------------------------------------------
-- Two streams merged, each item keyed by its side (0 left, 1 right).

data Merge {A : Set} : List A → List A → List (ℕ × A) → Set where
  done  : Merge [] [] []
  left  : ∀ {as bs m} a → Merge as bs m → Merge (a ∷ as) bs ((0 , a) ∷ m)
  right : ∀ {as bs m} b → Merge as bs m → Merge as (b ∷ bs) ((1 , b) ∷ m)

sides : {A : Set} {as bs : List A} {m : List (ℕ × A)} → Merge as bs m
      → (proj 0 m ≡ as) × (proj 1 m ≡ bs) × (∀ k → proj (suc (suc k)) m ≡ [])
sides done = refl , refl , λ k → refl
sides (left a m) with sides m
... | l , r , o = cong (a ∷_) l , r , o
sides (right b m) with sides m
... | l , r , o = l , cong (b ∷_) r , o

merge-any : {A : Set} {as bs : List A} {m m′ : List (ℕ × A)}
          → Merge as bs m → Merge as bs m′ → PerKey m m′
merge-any i i′ zero          = trans (fst (sides i)) (sym (fst (sides i′)))
merge-any i i′ (suc zero)    = trans (fst (snd (sides i))) (sym (fst (snd (sides i′))))
merge-any i i′ (suc (suc k)) = trans (snd (snd (sides i)) k) (sym (snd (snd (sides i′)) k))

-- ... and nothing across sides: two merges of the same streams differ.
merge-any-order : Merge (1 ∷ []) (2 ∷ []) ex₁ × Merge (1 ∷ []) (2 ∷ []) ex₂ × ¬ (ex₁ ≡ ex₂)
merge-any-order = left 1 (right 2 done) , right 2 (left 1 done) , λ ()

------------------------------------------------------------------------
-- Numbering within each key: the n-th item of key k is numbered n.

enum : {A : Set} → ℕ → List A → List (ℕ × A)
enum n []       = []
enum n (a ∷ as) = (n , a) ∷ enum (suc n) as

-- One counter per key; key k's is bumped.
bump : (ℕ → ℕ) → ℕ → (ℕ → ℕ)
bump c k j = at (j == k) (suc (c j)) (c j)

number : {A : Set} → (ℕ → ℕ) → List (ℕ × A) → List (ℕ × (ℕ × A))
number c []             = []
number c ((k , a) ∷ xs) = (k , (c k , a)) ∷ number (bump c k) xs

number-step : {A : Set} (c : ℕ → ℕ) (j k : ℕ) (a : A) (rest : List A)
              (got : List (ℕ × A)) (b : Bool) → (j == k) ≡ b
            → got ≡ enum (at b (suc (c j)) (c j)) rest
            → pick b (c k , a) got ≡ enum (c j) (pick b a rest)
number-step c j k a rest got true  e g with ==-sound j k e
... | refl = cong ((c j , a) ∷_) g
number-step c j k a rest got false e g = g

-- Key j's numbers are its items, numbered from where its counter stood.
proj-number : {A : Set} (c : ℕ → ℕ) (j : ℕ) (xs : List (ℕ × A))
            → proj j (number c xs) ≡ enum (c j) (proj j xs)
proj-number c j []             = refl
proj-number c j ((k , a) ∷ xs) =
  number-step c j k a (proj j xs) (proj j (number (bump c k) xs)) (j == k) refl
    (proj-number (bump c k) j xs)

number-resp : {A : Set} {xs ys : List (ℕ × A)} → PerKey xs ys
            → ∀ c → PerKey (number c xs) (number c ys)
number-resp {xs = xs} {ys} p c k =
  trans (proj-number c k xs) (trans (cong (enum (c k)) (p k)) (sym (proj-number c k ys)))
