{-# OPTIONS --without-K --safe #-}

-- `fold` against `scan`: a total ignores the order of its items, a running
-- tally does not. This is why a total (`fold::Reduce` of `Sum`) needs no
-- retries only, and a running total (`scan::Running`) also needs a
-- consistent order.

module FoldScan where

open import Data.Product using (_×_; _,_)
open import Data.List using (List; []; _∷_; sum)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; refl; prep; swap; trans)
open import Data.Nat using (ℕ; _+_)
open import Data.Nat.Properties using (+-assoc; +-comm)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; cong) renaming (trans to ≡-trans)

swap-+ : (x y t : ℕ) → x + (y + t) ≡ y + (x + t)
swap-+ x y t = ≡-trans (sym (+-assoc x y t)) (≡-trans (cong (_+ t) (+-comm x y)) (+-assoc y x t))

-- The total of any reordering is the same.
total-ignores-order : {xs ys : List ℕ} → xs ↭ ys → sum xs ≡ sum ys
total-ignores-order refl          = refl
total-ignores-order (prep x p)    = cong (x +_) (total-ignores-order p)
total-ignores-order (swap x y p)  = ≡-trans (cong (λ t → x + (y + t)) (total-ignores-order p)) (swap-+ x y _)
total-ignores-order (trans p q)   = ≡-trans (total-ignores-order p) (total-ignores-order q)

tally : ℕ → List ℕ → List ℕ
tally acc []       = []
tally acc (x ∷ xs) = (acc + x) ∷ tally (acc + x) xs

-- The same items, reordered: different running tallies.
tally-sees-order : (1 ∷ 2 ∷ []) ↭ (2 ∷ 1 ∷ []) × ¬ (tally 0 (1 ∷ 2 ∷ []) ≡ tally 0 (2 ∷ 1 ∷ []))
tally-sees-order = swap 1 2 refl , λ ()
