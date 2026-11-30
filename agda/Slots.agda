{-# OPTIONS --safe --without-K #-}

-- SLOTS: a container whose positions are names.
--
-- The model: `Slots n A` is a vector of length `n`; a position is a `Fin n`. The length is
-- in the type, so "a write keeps the shape" is the type of `write`, and "a push changes the
-- shape" is the type of `push`.
--
--   naperian-1/2      tabulate and lookup are inverse: slots ARE functions from positions.
--   get-put, put-get,
--   put-put           a position is a very well-behaved lens (the store-comonad coalgebra
--                     laws), for every position.
--   frame             a write at i is not seen at j ≠ i (separation).
--   write-commute     writes at different positions commute: a stream of (position, value)
--                     pairs may arrive in any order ACROSS positions.
--   write-last-wins   at one position the last write wins: WITHIN a position the order
--                     matters, and a write repeated in place changes nothing (put-put at
--                     x = y). That is the need std's maps already state (a `Last` per key).
--   act-id, act-∘     functions on positions act on slots (a right action); so
--   act-involution    an involution applied twice is the identity, and
--   act-commute       commuting re-indexings commute as actions.
--   read-in-index-order  reading gives each position once, in index order: a fact about
--                     positions, whatever was written.
--   push-keeps-names  growing at the end adds one name and renames none.
--   remove-renames    removing in the middle renames every later position (a counterexample),
--                     so `remove`/`insert` belong to sequences, not to slots.
--   write-breaks-sorted, write-breaks-distinct
--                     what a write destroys: any claim about the values as a whole.

module Slots where

open import Data.Nat using (ℕ; zero; suc; _≤_; z≤n; s≤s)
open import Data.Fin using (Fin; zero; suc)
open import Data.List using (List; []; _∷_)
open import Data.Product using (_×_; _,_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)

infixr 5 _∷_

data Slots (A : Set) : ℕ → Set where
  []  : Slots A zero
  _∷_ : ∀ {n} → A → Slots A n → Slots A (suc n)

private variable
  A : Set
  n : ℕ

lookup : Slots A n → Fin n → A
lookup (x ∷ xs) zero    = x
lookup (x ∷ xs) (suc i) = lookup xs i

tabulate : (Fin n → A) → Slots A n
tabulate {n = zero}  f = []
tabulate {n = suc n} f = f zero ∷ tabulate (λ i → f (suc i))

-- write keeps the shape: the length in the result is the length in the argument.
write : Slots A n → Fin n → A → Slots A n
write (x ∷ xs) zero    y = y ∷ xs
write (x ∷ xs) (suc i) y = x ∷ write xs i y

-- ---------------------------------------------------------------- Naperian

naperian-1 : (xs : Slots A n) → tabulate (lookup xs) ≡ xs
naperian-1 []       = refl
naperian-1 (x ∷ xs) = cong (x ∷_) (naperian-1 xs)

naperian-2 : (f : Fin n → A) (i : Fin n) → lookup (tabulate f) i ≡ f i
naperian-2 f zero    = refl
naperian-2 f (suc i) = naperian-2 (λ j → f (suc j)) i

-- two slot arrays that agree at every position are equal: positions are all there is.
ext : (xs ys : Slots A n) → (∀ i → lookup xs i ≡ lookup ys i) → xs ≡ ys
ext []       []       h = refl
ext (x ∷ xs) (y ∷ ys) h = cong₂ _∷_ (h zero) (ext xs ys (λ i → h (suc i)))

tabulate-cong : (f g : Fin n → A) → (∀ i → f i ≡ g i) → tabulate f ≡ tabulate g
tabulate-cong {n = zero}  f g h = refl
tabulate-cong {n = suc n} f g h =
  cong₂ _∷_ (h zero) (tabulate-cong (λ i → f (suc i)) (λ i → g (suc i)) (λ i → h (suc i)))

-- ---------------------------------------------------------------- the lens at a position

get-put : (xs : Slots A n) (i : Fin n) → write xs i (lookup xs i) ≡ xs
get-put (x ∷ xs) zero    = refl
get-put (x ∷ xs) (suc i) = cong (x ∷_) (get-put xs i)

put-get : (xs : Slots A n) (i : Fin n) (y : A) → lookup (write xs i y) i ≡ y
put-get (x ∷ xs) zero    y = refl
put-get (x ∷ xs) (suc i) y = put-get xs i y

put-put : (xs : Slots A n) (i : Fin n) (y z : A) → write (write xs i y) i z ≡ write xs i z
put-put (x ∷ xs) zero    y z = refl
put-put (x ∷ xs) (suc i) y z = cong (x ∷_) (put-put xs i y z)

-- a retry in place (the same write again) changes nothing
write-retry : (xs : Slots A n) (i : Fin n) (y : A) → write (write xs i y) i y ≡ write xs i y
write-retry xs i y = put-put xs i y y

-- at one position, the last write wins
write-last-wins : (xs : Slots A n) (i : Fin n) (y z : A) →
                  lookup (write (write xs i y) i z) i ≡ z
write-last-wins xs i y z = put-get (write xs i y) i z

-- ---------------------------------------------------------------- separation

suc-injective : {i j : Fin n} → Fin.suc i ≡ suc j → i ≡ j
suc-injective refl = refl

frame : (xs : Slots A n) (i j : Fin n) (y : A) → i ≢ j → lookup (write xs i y) j ≡ lookup xs j
frame (x ∷ xs) zero    zero    y i≢j = ⊥-elim (i≢j refl)
frame (x ∷ xs) zero    (suc j) y i≢j = refl
frame (x ∷ xs) (suc i) zero    y i≢j = refl
frame (x ∷ xs) (suc i) (suc j) y i≢j = frame xs i j y (λ e → i≢j (cong suc e))

write-commute : (xs : Slots A n) (i j : Fin n) (y z : A) → i ≢ j →
                write (write xs i y) j z ≡ write (write xs j z) i y
write-commute (x ∷ xs) zero    zero    y z i≢j = ⊥-elim (i≢j refl)
write-commute (x ∷ xs) zero    (suc j) y z i≢j = refl
write-commute (x ∷ xs) (suc i) zero    y z i≢j = refl
write-commute (x ∷ xs) (suc i) (suc j) y z i≢j =
  cong (x ∷_) (write-commute xs i j y z (λ e → i≢j (cong suc e)))

-- ---------------------------------------------------------------- re-indexing acts on slots

-- the slots re-read through a function on positions: (act σ xs)[i] = xs[σ i]
act : (Fin n → Fin n) → Slots A n → Slots A n
act σ xs = tabulate (λ i → lookup xs (σ i))

act-id : (xs : Slots A n) → act (λ i → i) xs ≡ xs
act-id xs = naperian-1 xs

act-∘ : (σ π : Fin n → Fin n) (xs : Slots A n) → act σ (act π xs) ≡ act (λ i → π (σ i)) xs
act-∘ σ π xs =
  tabulate-cong (λ i → lookup (act π xs) (σ i)) (λ i → lookup xs (π (σ i)))
                (λ i → naperian-2 (λ j → lookup xs (π j)) (σ i))

act-cong : (σ π : Fin n → Fin n) (xs : Slots A n) → (∀ i → σ i ≡ π i) → act σ xs ≡ act π xs
act-cong σ π xs h =
  tabulate-cong (λ i → lookup xs (σ i)) (λ i → lookup xs (π i)) (λ i → cong (lookup xs) (h i))

-- an involution of the positions, applied twice, is the identity (bit reversal, negation
-- mod n, reverse)
act-involution : (σ : Fin n → Fin n) → (∀ i → σ (σ i) ≡ i) →
                 (xs : Slots A n) → act σ (act σ xs) ≡ xs
act-involution σ inv xs =
  trans (act-∘ σ σ xs) (trans (act-cong (λ i → σ (σ i)) (λ i → i) xs inv) (act-id xs))

-- re-indexings that commute as functions commute as actions (disjoint transpositions do)
act-commute : (σ π : Fin n → Fin n) → (∀ i → σ (π i) ≡ π (σ i)) →
              (xs : Slots A n) → act σ (act π xs) ≡ act π (act σ xs)
act-commute σ π comm xs =
  trans (act-∘ σ π xs)
        (trans (act-cong (λ i → π (σ i)) (λ i → σ (π i)) xs (λ i → sym (comm i)))
               (sym (act-∘ π σ xs)))

-- ---------------------------------------------------------------- reading

toList : Slots A n → List A
toList []       = []
toList (x ∷ xs) = x ∷ toList xs

positions : (n : ℕ) → Slots (Fin n) n
positions n = tabulate (λ i → i)

mapS : {B : Set} → (A → B) → Slots A n → Slots B n
mapS f []       = []
mapS f (x ∷ xs) = f x ∷ mapS f xs

mapS-tabulate : {B : Set} (g : A → B) (f : Fin n → A) → mapS g (tabulate f) ≡ tabulate (λ i → g (f i))
mapS-tabulate {n = zero}  g f = refl
mapS-tabulate {n = suc n} g f = cong (g (f zero) ∷_) (mapS-tabulate g (λ i → f (suc i)))

-- reading the slots is reading the positions in index order and looking each one up:
-- each position once, in index order, whatever the values are.
read-in-index-order : (xs : Slots A n) → toList xs ≡ toList (mapS (lookup xs) (positions n))
read-in-index-order {n = n} xs =
  cong toList (sym (trans (mapS-tabulate (lookup xs) (λ i → i)) (naperian-1 xs)))

-- ---------------------------------------------------------------- growing and shrinking

-- push changes the shape: the length in the result is one more.
push : Slots A n → A → Slots A (suc n)
push []       y = y ∷ []
push (x ∷ xs) y = x ∷ push xs y

-- an old position, as a position of the longer array
old : Fin n → Fin (suc n)
old zero    = zero
old (suc i) = suc (old i)

-- the new position
new : (n : ℕ) → Fin (suc n)
new zero    = zero
new (suc n) = suc (new n)

push-keeps-names : (xs : Slots A n) (y : A) (i : Fin n) → lookup (push xs y) (old i) ≡ lookup xs i
push-keeps-names (x ∷ xs) y zero    = refl
push-keeps-names (x ∷ xs) y (suc i) = push-keeps-names xs y i

push-new-name : (xs : Slots A n) (y : A) → lookup (push xs y) (new n) ≡ y
push-new-name []       y = refl
push-new-name (x ∷ xs) y = push-new-name xs y

-- removing in the middle: every later item gets a new name.
remove : Slots A (suc n) → Fin (suc n) → Slots A n
remove (x ∷ xs)               zero    = xs
remove {n = suc n} (x ∷ xs)   (suc i) = x ∷ remove xs i
remove {n = zero}  (x ∷ [])   (suc ())

abc : Slots ℕ 3
abc = 10 ∷ 20 ∷ 30 ∷ []

-- position 1 held 20; after removing position 0 it holds 30: the name 1 now means another
-- item. So an index kept elsewhere (a slab key, the inverse of a permutation) is wrong.
remove-renames : lookup abc (suc zero) ≡ 20 × lookup (remove abc zero) (suc zero) ≡ 30
remove-renames = refl , refl

-- ---------------------------------------------------------------- what a write destroys

data Sorted : List ℕ → Set where
  nil  : Sorted []
  one  : ∀ {x} → Sorted (x ∷ [])
  cons : ∀ {x y ys} → x ≤ y → Sorted (y ∷ ys) → Sorted (x ∷ y ∷ ys)

sorted-12 : Sorted (toList (1 ∷ 2 ∷ []))
sorted-12 = cons (s≤s z≤n) one

-- one write, same shape, same positions: no longer sorted.
write-breaks-sorted : ¬ Sorted (toList (write (1 ∷ 2 ∷ []) zero 3))
write-breaks-sorted (cons (s≤s (s≤s ())) _)

-- "all values differ" is a claim about values: one write makes two positions hold the same
-- value. The positions are still two.
write-breaks-distinct : lookup (write (1 ∷ 2 ∷ []) zero 2) zero ≡ lookup (write (1 ∷ 2 ∷ []) zero 2) (suc zero)
write-breaks-distinct = refl
