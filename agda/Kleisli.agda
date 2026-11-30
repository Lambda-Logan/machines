{-# OPTIONS --without-K --safe #-}

-- THE FALLIBLE STATE (`TryMutatedBy`) IS THE SAME ALGEBRA, ON ANOTHER CARRIER.
--
-- A step that may refuse, `try : S → A → E ⊎ S`, is an arrow of the Kleisli category of
-- `E ⊎ _`. Its Kleisli extension `lift : E ⊎ S → A → E ⊎ S` is an ordinary, total step on
-- the carrier `E ⊎ S`, in which an error is an absorbing state.
--
--   stop-is-lift      feeding until the first refusal, giving the state up with the error,
--                     IS the ordinary fold of `lift`. So stopping early is not a new
--                     kind of fold: the rest of the stream could not have changed the
--                     answer (`error-absorbs`).
--   fallible-exact    hence the square of `Square.agda` holds verbatim for a fallible
--                     state: it is blind to reordering exactly when its LIFTED steps
--                     commute, and to retries in place exactly when a LIFTED step is
--                     idempotent.
--
-- So fallibility does not by itself force an order. Whether it does is the old law, read
-- on `lift`:
--   option-any-order  a refusal that depends on the item alone, with one possible error
--                     (`Option`: every `None` is the same answer), over a step that
--                     commutes: the lifted steps commute. Any order will do.
--   which-error       two possible errors: which one is reported depends on the order
--                     (`Result`: the first `Err`).
--   ceiling-sees-order a refusal that depends on the state: up then down from the
--                     ceiling is refused, down then up is not, though with no ceiling the
--                     steps commute (`fold::Plus`: 127 + 1 - 1 in `i8`).
--
-- All of this is about the answer `E ⊎ S`, where the error replaces the state. Rust's
-- `try_eat(&mut self) -> Result<(), E>` leaves the caller holding the state as well:
--   kept              its type is `S → A → S × Maybe E`, and `given-up` forgets the state.
--   kept-sees-order   what is left in the state after a refusal depends on the order even
--                     in the `option-any-order` case. Whoever reads the state after an
--                     error needs a consistent order; whoever drops it need not.

module Kleisli where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)
open import Square

infixr 1 _⊎_
data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

data Maybe (A : Set) : Set where
  nothing : Maybe A
  just    : A → Maybe A

module Lifted {S A E : Set} (try : S → A → E ⊎ S) where

  -- The Kleisli extension: a total step on `E ⊎ S`.
  lift : E ⊎ S → A → E ⊎ S
  lift (inl e) _ = inl e
  lift (inr s) x = try s x

  -- Feed until the first refusal; nothing after it is read.
  stop : E ⊎ S → List A → E ⊎ S
  stop (inl e) _        = inl e
  stop (inr s) []       = inr s
  stop (inr s) (x ∷ xs) = stop (try s x) xs

  error-absorbs : ∀ e xs → feed lift (inl e) xs ≡ inl e
  error-absorbs e []       = refl
  error-absorbs e (x ∷ xs) = error-absorbs e xs

  stop-is-lift : ∀ r xs → stop r xs ≡ feed lift r xs
  stop-is-lift (inl e) xs       = sym (error-absorbs e xs)
  stop-is-lift (inr s) []       = refl
  stop-is-lift (inr s) (x ∷ xs) = stop-is-lift (try s x) xs

  open Laws lift

  -- The square, for a state that may refuse.
  fallible-sound : ∀ {u c} → AsksU u → AsksC c
                 → ∀ {xs ys} → Same u c xs ys → ∀ r → stop r xs ≡ stop r ys
  fallible-sound i k {xs} {ys} p r =
    trans (stop-is-lift r xs) (trans (sound i k p r) (sym (stop-is-lift r ys)))

  fallible-complete : ∀ u c → (∀ {xs ys} → Same u c xs ys → ∀ r → stop r xs ≡ stop r ys)
                    → AsksU u × AsksC c
  fallible-complete u c b =
    complete u c (λ {xs} {ys} p r → trans (sym (stop-is-lift r xs)) (trans (b p r) (stop-is-lift r ys)))

------------------------------------------------------------------------
-- `Option`: the refusal depends on the item alone, and there is one error.

module OptionLike {S A : Set} (step : S → A → S) (good : A → Bool) where

  sel : Bool → S → ⊤ ⊎ S
  sel true  s = inr s
  sel false _ = inl tt

  try : S → A → ⊤ ⊎ S
  try s x = sel (good x) (step s x)

  open Lifted try

  commutes-at : ∀ bx by s x y → good x ≡ bx → good y ≡ by
              → step (step s x) y ≡ step (step s y) x
              → lift (sel bx (step s x)) y ≡ lift (sel by (step s y)) x
  commutes-at true  true  s x y px py c = both px py
    where
    both : good x ≡ true → good y ≡ true
         → sel (good y) (step (step s x) y) ≡ sel (good x) (step (step s y) x)
    both p q = trans (cong (λ b → sel b (step (step s x) y)) q)
                     (trans (cong inr c) (sym (cong (λ b → sel b (step (step s y) x)) p)))
  commutes-at true  false s x y px py c = cong (λ b → sel b (step (step s x) y)) py
  commutes-at false true  s x y px py c = sym (cong (λ b → sel b (step (step s y) x)) px)
  commutes-at false false s x y px py c = refl

  option-any-order : Laws.Commutes step → Laws.Commutes lift
  option-any-order c (inl tt) x y = refl
  option-any-order c (inr s)  x y = commutes-at (good x) (good y) s x y refl refl (c s x y)

------------------------------------------------------------------------
-- `Result`: two possible errors. The state eats nothing; an item is an error or not.

which : ⊤ → Maybe ℕ → ℕ ⊎ ⊤
which tt nothing  = inr tt
which tt (just e) = inl e

which-error :
    (Lifted.stop which (inr tt) (just 1 ∷ just 2 ∷ []) ≡ inl 1)
  × (Lifted.stop which (inr tt) (just 2 ∷ just 1 ∷ []) ≡ inl 2)
which-error = refl , refl

------------------------------------------------------------------------
-- A refusal that depends on the state: a counter with a ceiling of one.

ceiling : ℕ → Bool → ⊤ ⊎ ℕ        -- true: up, false: down
ceiling zero    true  = inr 1
ceiling (suc n) true  = inl tt
ceiling zero    false = inr 0
ceiling (suc n) false = inr n

ceiling-sees-order :
    (Lifted.stop ceiling (inr 1) (true ∷ false ∷ []) ≡ inl tt)
  × (Lifted.stop ceiling (inr 1) (false ∷ true ∷ []) ≡ inr 1)
ceiling-sees-order = refl , refl

------------------------------------------------------------------------
-- The state kept. `try_eat(&mut self) -> Result<(), E>` leaves the state with the caller.

module Kept {S A E : Set} (try-kept : S → A → S × Maybe E) where

  -- Forget the state when there is an error: the Kleisli arrow.
  given-up : S → A → E ⊎ S
  given-up s x with try-kept s x
  ... | s′ , nothing = inr s′
  ... | _  , just e  = inl e

  -- Feed until the first refusal; the state stays.
  stop-kept : S → List A → S × Maybe E
  stop-kept s []       = s , nothing
  stop-kept s (x ∷ xs) with try-kept s x
  ... | s′ , nothing = stop-kept s′ xs
  ... | s′ , just e  = s′ , just e

-- A total that refuses a zero and is left as it was. The answer `E ⊎ S` is the same in
-- both orders (`option-any-order`); the state left behind is not.
total? : ℕ → ℕ → ℕ × Maybe ⊤
total? n zero    = n , just tt
total? n (suc x) = n + suc x , nothing

kept-sees-order :
    (Kept.stop-kept total? 0 (1 ∷ 0 ∷ 2 ∷ []) ≡ (1 , just tt))
  × (Kept.stop-kept total? 0 (2 ∷ 0 ∷ 1 ∷ []) ≡ (2 , just tt))
  × (Lifted.stop (Kept.given-up total?) (inr 0) (1 ∷ 0 ∷ 2 ∷ []) ≡ inl tt)
  × (Lifted.stop (Kept.given-up total?) (inr 0) (2 ∷ 0 ∷ 1 ∷ []) ≡ inl tt)
kept-sees-order = refl , refl , refl , refl
