{-# OPTIONS --without-K --safe #-}

-- The exit policy (`execution::ExitPolicy`): which answers survive a reader
-- that stops early, and where a run's ending can come from.
--
-- * Cut tolerance: on a non-empty prefix the first item is exact
--   (`first-prefix-exact`), so `fold::Head` may stop early; the largest is
--   only a lower bound (`max-prefix-bound`) and the last is wrong
--   (`last-prefix-wrong`), so a fold's answer needs the whole stream
--   (`MustFinish`), and a fold followed by a reader that stops early is
--   refused.
-- * A run ends as its input ended, or as the machine's own stop says, and in
--   no other way (`exit-source`); so a machine that stops only to say "done"
--   keeps a finished input finished (`stays-final`).

-- NOTE (lattice of 8b1c59e): the crate's exit clause is now two bits (truncatable, whole;
-- `Lattice.Given`/`Need`). The first part here (cut tolerance) still licenses `MustFinish`
-- and `CanExitEarly`. The `Exit` of the second part is the WHOLE bit only (`final` = whole,
-- `cut` = a part); it does not model truncatable, `Prefix` or `EveryPrefix`.

module ExitPolicy where

open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.List using (List; []; _∷_; _++_; foldr)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _⊔_; _≤_; z≤n)
open import Data.Nat.Properties using (⊔-monoʳ-≤)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl) renaming (trans to ≡-trans)

------------------------------------------------------------------------
-- Cut tolerance. Max on any prefix is a lower bound on Max of the
-- whole; First is exact on a non-empty prefix; Last on a prefix is wrong.

maxL : List ℕ → ℕ
maxL = foldr _⊔_ 0

max-prefix-bound : (xs ys : List ℕ) → maxL xs ≤ maxL (xs ++ ys)
max-prefix-bound []       ys = z≤n
max-prefix-bound (x ∷ xs) ys = ⊔-monoʳ-≤ x (max-prefix-bound xs ys)

firstL : List ℕ → Maybe ℕ
firstL []      = nothing
firstL (x ∷ _) = just x

first-prefix-exact : (x : ℕ) (xs ys : List ℕ) → firstL (x ∷ xs) ≡ firstL ((x ∷ xs) ++ ys)
first-prefix-exact x xs ys = refl

lastL : List ℕ → Maybe ℕ
lastL []           = nothing
lastL (x ∷ [])     = just x
lastL (x ∷ y ∷ ys) = lastL (y ∷ ys)

last-prefix-wrong : ¬ (lastL (1 ∷ []) ≡ lastL ((1 ∷ []) ++ (2 ∷ [])))
last-prefix-wrong ()

------------------------------------------------------------------------
-- How a run ends:  out.exit = input.exit ∨ Stop::Exit.

data Exit : Set where
  final cut : Exit

data Step (S Y : Set) : Set where
  continue : Y → Step S Y
  stop     : S → Step S Y

module Run {St X Y S : Set} (step : St → X → St × Step S Y) (exit : S → Exit) where

  mutual
    run : St → List X → Exit → List Y × Exit
    run s []       e = [] , e
    run s (x ∷ xs) e = go (step s x) xs e

    go : St × Step S Y → List X → Exit → List Y × Exit
    go (s′ , continue y) xs e = (y ∷ proj₁ (run s′ xs e)) , proj₂ (run s′ xs e)
    go (s′ , stop t)     xs e = [] , exit t

  -- The output's exit is the input's, or the one the machine's
  -- Break reports. Nothing else.
  mutual
    exit-source : (s : St) (xs : List X) (e : Exit)
                → (proj₂ (run s xs e) ≡ e) ⊎ (Σ S λ t → proj₂ (run s xs e) ≡ exit t)
    exit-source s []       e = inj₁ refl
    exit-source s (x ∷ xs) e = go-source (step s x) xs e

    go-source : (p : St × Step S Y) (xs : List X) (e : Exit)
              → (proj₂ (go p xs e) ≡ e) ⊎ (Σ S λ t → proj₂ (go p xs e) ≡ exit t)
    go-source (s′ , continue y) xs e = exit-source s′ xs e
    go-source (s′ , stop t)     xs e = inj₂ (t , refl)

  -- ... so a machine whose Break can only say "done" keeps a final input final.
  stays-final : ((t : S) → exit t ≡ final) → (s : St) (xs : List X) → proj₂ (run s xs final) ≡ final
  stays-final only-done s xs with exit-source s xs final
  ... | inj₁ eq       = eq
  ... | inj₂ (t , eq) = ≡-trans eq (only-done t)
