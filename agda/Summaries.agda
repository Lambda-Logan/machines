{-# OPTIONS --without-K --safe #-}

-- The summaries of `fold`, over ℕ, with the additions the crate uses: which
-- ignore the order of their items, which ignore repeats, and which see them.
-- A machine reads from the left and `foldr` from the right; a result that is
-- the same for every reordering is the same for both.

module Summaries where

open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; _++_; foldr)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Binary.Permutation.Propositional
  using (_↭_; refl; prep; swap) renaming (trans to ↭-trans)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc; _+_; _⊓_; _⊔_; _≤_; _≤?_)
open import Data.Nat.Properties
  using (+-assoc; +-comm; ≤-trans; ≤-antisym; ≰⇒>; <⇒≤; m≤n+m; m≤n⇒m⊓n≡m; m≥n⇒m⊓n≡n;
         m≤m⊔n; m≤n⊔m; ⊔-lub)
open import Data.Product using (_×_; _,_)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; cong)
  renaming (trans to ≡-trans)

-- A step that lets any two items trade places gives one result for every
-- reordering of the items.
module Reorder {A B : Set} (step : A → B → B) (z : B)
               (exchange : ∀ x y b → step x (step y b) ≡ step y (step x b)) where
  run : List A → B
  run = foldr step z

  ignores-order : ∀ {xs ys} → xs ↭ ys → run xs ≡ run ys
  ignores-order refl         = refl
  ignores-order (prep x p)   = cong (step x) (ignores-order p)
  ignores-order (swap x y p) =
    ≡-trans (cong (λ t → step x (step y t)) (ignores-order p)) (exchange x y _)
  ignores-order (↭-trans p q) = ≡-trans (ignores-order p) (ignores-order q)

swap-+ : (x y t : ℕ) → x + (y + t) ≡ y + (x + t)
swap-+ x y t =
  ≡-trans (sym (+-assoc x y t)) (≡-trans (cong (_+ t) (+-comm x y)) (+-assoc y x t))

------------------------------------------------------------------------
-- Saturating: the total stops at the cap `M` (an unsigned type's maximum).

module Saturating (M : ℕ) where
  sat : ℕ → ℕ → ℕ
  sat x t = (x + t) ⊓ M

  -- Capping early or late gives the same.
  cap-late : ∀ x s → (x + s ⊓ M) ⊓ M ≡ (x + s) ⊓ M
  cap-late x s with s ≤? M
  ... | yes s≤M = cong (λ u → (x + u) ⊓ M) (m≤n⇒m⊓n≡m s≤M)
  ... | no  s≰M =
    let M≤s = <⇒≤ (≰⇒> s≰M) in
    ≡-trans (cong (λ u → (x + u) ⊓ M) (m≥n⇒m⊓n≡n M≤s))
            (≡-trans (m≥n⇒m⊓n≡n (m≤n+m M x))
                     (sym (m≥n⇒m⊓n≡n (≤-trans M≤s (m≤n+m s x)))))

  exchange : ∀ x y t → sat x (sat y t) ≡ sat y (sat x t)
  exchange x y t =
    ≡-trans (cap-late x (y + t))
            (≡-trans (cong (_⊓ M) (swap-+ x y t)) (sym (cap-late y (x + t))))

  open Reorder sat 0 exchange public using () renaming (ignores-order to saturating-ignores-order)

------------------------------------------------------------------------
-- Checked: the total, or `nothing` once it passes `M`; `nothing` stays.

module Checked (M : ℕ) where
  cap : ℕ → Maybe ℕ
  cap s with s ≤? M
  ... | yes _ = just s
  ... | no  _ = nothing

  chk : ℕ → Maybe ℕ → Maybe ℕ
  chk x nothing  = nothing
  chk x (just t) = cap (x + t)

  -- Adding to a capped total is capping the larger total.
  chk-cap : ∀ x s → chk x (cap s) ≡ cap (x + s)
  chk-cap x s with s ≤? M
  ... | yes _   = refl
  ... | no  s≰M with x + s ≤? M
  ...   | yes x+s≤M = ⊥-elim (s≰M (≤-trans (m≤n+m s x) x+s≤M))
  ...   | no  _     = refl

  exchange : ∀ x y r → chk x (chk y r) ≡ chk y (chk x r)
  exchange x y nothing  = refl
  exchange x y (just t) =
    ≡-trans (chk-cap x (y + t)) (≡-trans (cong cap (swap-+ x y t)) (sym (chk-cap y (x + t))))

  open Reorder chk (just 0) exchange public using () renaming (ignores-order to checked-ignores-order)

------------------------------------------------------------------------
-- Count: the number of items ignores order, and sees repeats.

open Reorder {ℕ} (λ _ n → suc n) 0 (λ _ _ _ → refl) public using ()
  renaming (run to count; ignores-order to count-ignores-order)

count-sees-repeat : ¬ (count (1 ∷ []) ≡ count (1 ∷ 1 ∷ []))
count-sees-repeat ()

------------------------------------------------------------------------
-- Max: the largest ignores order and repeats: lists with the same members
-- have the same largest item.

maxL : List ℕ → ℕ
maxL = foldr _⊔_ 0

below-max : ∀ {a} {xs : List ℕ} → a ∈ xs → a ≤ maxL xs
below-max {xs = x ∷ xs} (here refl) = m≤m⊔n x (maxL xs)
below-max {xs = x ∷ xs} (there p)   = ≤-trans (below-max p) (m≤n⊔m x (maxL xs))

max-below : ∀ {xs ys : List ℕ} → (∀ {a} → a ∈ xs → a ∈ ys) → maxL xs ≤ maxL ys
max-below {[]}     _   = Data.Nat.z≤n
max-below {x ∷ xs} sub = ⊔-lub (below-max (sub (here refl))) (max-below (λ p → sub (there p)))

max-ignores-order-and-repeats : ∀ {xs ys : List ℕ} →
  (∀ {a} → a ∈ xs → a ∈ ys) → (∀ {a} → a ∈ ys → a ∈ xs) → maxL xs ≡ maxL ys
max-ignores-order-and-repeats xs⊆ys ys⊆xs = ≤-antisym (max-below xs⊆ys) (max-below ys⊆xs)

------------------------------------------------------------------------
-- First and Last.

firstL : List ℕ → Maybe ℕ
firstL []      = nothing
firstL (x ∷ _) = just x

lastL : List ℕ → Maybe ℕ
lastL []       = nothing
lastL (x ∷ []) = just x
lastL (_ ∷ xs) = lastL xs

-- Nothing after the first item matters, a late repeat included.
first-ignores-late : ∀ x xs ys → firstL ((x ∷ xs) ++ ys) ≡ firstL (x ∷ xs)
first-ignores-late x xs ys = refl

-- The first item depends on the order.
first-sees-order : (1 ∷ 2 ∷ []) ↭ (2 ∷ 1 ∷ []) × ¬ (firstL (1 ∷ 2 ∷ []) ≡ firstL (2 ∷ 1 ∷ []))
first-sees-order = swap 1 2 refl , λ ()

-- The last item depends on the order, and on a late repeat.
last-sees-order : (1 ∷ 2 ∷ []) ↭ (2 ∷ 1 ∷ []) × ¬ (lastL (1 ∷ 2 ∷ []) ≡ lastL (2 ∷ 1 ∷ []))
last-sees-order = swap 1 2 refl , λ ()

last-sees-repeat : ¬ (lastL (1 ∷ 2 ∷ []) ≡ lastL (1 ∷ 2 ∷ 1 ∷ []))
last-sees-repeat ()
