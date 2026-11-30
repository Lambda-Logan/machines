{-# OPTIONS --without-K --safe #-}

-- What a push machine (a machine whose output goes into a consumer passed as an
-- argument) IS, and how it relates to a lending machine. Values only: this model
-- cannot see borrows, so it settles expressive power, not lifetimes.

module Push where

open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.List using (List; []; _∷_; _++_; foldl)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.Nat using (ℕ)
open import Data.Unit using (⊤; tt)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

module _ {S I O : Set} where

  -- a step generic in the consumer M it pushes into
  Push : Set₁
  Push = (M : Set) → (M → O → M) → S → I → M → S × M

  snoc : List O → O → List O
  snoc xs o = xs ++ (o ∷ [])

  -- The free theorem of the type `Push` (parametricity in M). Agda cannot prove it
  -- for all p internally; it is an explicit hypothesis, shown below to hold for
  -- every machine built from a list function.
  Natural : Push → Set₁
  Natural p = {M N : Set} (k : M → O → M) (k′ : N → O → N) (h : M → N)
            → ((m : M) (o : O) → h (k m o) ≡ k′ (h m) o)
            → (s : S) (i : I) (m : M)
            → p N k′ s i (h m) ≡ (proj₁ (p M k s i m) , h (proj₂ (p M k s i m)))

  foldl-snoc : {M : Set} (k : M → O → M) (m : M) (xs : List O) (o : O)
             → foldl k m (snoc xs o) ≡ k (foldl k m xs) o
  foldl-snoc k m []       o = refl
  foldl-snoc k m (x ∷ xs) o = foldl-snoc k (k m x) xs o

  -- what it emits for one input: run it into the free consumer, a list
  emits : Push → S → I → S × List O
  emits p s i = p (List O) snoc s i []

  -- THEOREM. A push machine is a Mealy machine whose output is a list:
  -- new state, and the emissions folded into the consumer. Nothing more.
  push-is-list : (p : Push) → Natural p → (M : Set) (k : M → O → M) (s : S) (i : I) (m : M)
               → p M k s i m ≡ (proj₁ (emits p s i) , foldl k m (proj₂ (emits p s i)))
  push-is-list p nat M k s i m = nat snoc k (foldl k m) (foldl-snoc k m) s i []

  -- the other direction: a list-valued step as a push machine
  ofList : (S → I → S × List O) → Push
  ofList f M k s i m = proj₁ (f s i) , foldl k m (proj₂ (f s i))

  foldl-hom : {M N : Set} (k : M → O → M) (k′ : N → O → N) (h : M → N)
            → ((m : M) (o : O) → h (k m o) ≡ k′ (h m) o)
            → (xs : List O) (m : M) → foldl k′ (h m) xs ≡ h (foldl k m xs)
  foldl-hom k k′ h hom []       m = refl
  foldl-hom k k′ h hom (x ∷ xs) m =
    trans (cong (λ z → foldl k′ z xs) (sym (hom m x))) (foldl-hom k k′ h hom xs (k m x))

  ofList-natural : (f : S → I → S × List O) → Natural (ofList f)
  ofList-natural f k k′ h hom s i m = cong (proj₁ (f s i) ,_) (foldl-hom k k′ h hom (proj₂ (f s i)) m)

  foldl-snoc-list : (ys xs : List O) → foldl snoc ys xs ≡ ys ++ xs
  foldl-snoc-list ys []       = sym (++-identityʳ ys)
  foldl-snoc-list ys (x ∷ xs) = trans (foldl-snoc-list (snoc ys x) xs) (++-assoc ys (x ∷ []) xs)

  -- THEOREM. ... and the two directions are inverse.
  emits-ofList : (f : S → I → S × List O) (s : S) (i : I) → emits (ofList f) s i ≡ f s i
  emits-ofList f s i = cong (proj₁ (f s i) ,_) (foldl-snoc-list [] (proj₂ (f s i)))

  -- A lending machine: one output per step, and it is a view of the new state.
  record Lend : Set where
    field
      step : S → I → S
      view : S → O
  open Lend

  toPush : Lend → Push
  toPush l = ofList (λ s i → step l s i , view l (step l s i) ∷ [])

  -- THEOREM. Every lending machine is a push machine, and nothing is lost.
  lend-embeds : (l : Lend) (s : S) (i : I) → emits (toPush l) s i ≡ (step l s i , view l (step l s i) ∷ [])
  lend-embeds l s i = refl

-- THEOREM. Not the other way: a push machine that emits twice per input is
-- lawful (natural) and is the push form of no lending machine.
twice : Push {⊤} {ℕ} {ℕ}
twice = ofList (λ s i → s , i ∷ i ∷ [])

twice-natural : Natural twice
twice-natural = ofList-natural (λ s i → s , i ∷ i ∷ [])

twice-is-no-lender : (l : Lend {⊤} {ℕ} {ℕ}) → ¬ (emits (toPush l) tt 0 ≡ emits twice tt 0)
twice-is-no-lender l ()
