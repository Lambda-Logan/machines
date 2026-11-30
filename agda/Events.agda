{-# OPTIONS --without-K --safe #-}

-- Requests in flight at EVENT granularity. A request is not one atomic
-- handler step: it expands to a tree of atomic events (for the two-part
-- handler: start, then I/O, then finish), and two computations' events may
-- interleave arbitrarily. Builds on Concurrent.agda (`together≡in-turn`, `cancel-then-retry`,
-- `apart⇒in-turn`).

module Events where

open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.List using (List; []; _∷_)
open import Data.Bool using (Bool; true; false)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Unit using (⊤; tt)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

open import Concurrent

module Nested
  (Req : Set) (Resp : Req → Set)                       -- what computations ask
  (Ev : Set) (Out : Ev → Set)                          -- atomic events on handler state
  (D : Set) (step : (e : Ev) → D → Out e × D)
  (h : (q : Req) → Requests.Free Ev Out (Resp q))      -- a request is a tree of events
  where

  module O  = Requests Req Resp
  module E  = Requests Ev Out
  module EH = E.Handler D step

  -- the handler as Concurrent.agda sees it: a whole request, run atomically
  answer : (q : Req) → D → Resp q × D
  answer q d = EH.interp (h q) d

  module OH = O.Handler D answer

  bind : {X A : Set} → E.Free X → (X → E.Free A) → E.Free A
  bind (E.pure x)  f = f x
  bind (E.ask e k) f = E.ask e (λ r → bind (k r) f)

  -- replace every request by its tree of events
  expand : {A : Set} → O.Free A → E.Free A
  expand (O.pure a)  = E.pure a
  expand (O.ask q k) = bind (h q) (λ r → expand (k r))

  interp-bind : {X A : Set} (m : E.Free X) (f : X → E.Free A) (d : D)
              → EH.interp (bind m f) d
                ≡ EH.interp (f (proj₁ (EH.interp m d))) (proj₂ (EH.interp m d))
  interp-bind (E.pure x)  f d = refl
  interp-bind (E.ask e k) f d = interp-bind (k (proj₁ (step e d))) f (proj₂ (step e d))

  -- THEOREM. Run alone, the expanded computation is the atomic one.
  expand-correct : {A : Set} (t : O.Free A) (d : D) → EH.interp (expand t) d ≡ OH.interp t d
  expand-correct (O.pure a)  d = refl
  expand-correct (O.ask q k) d =
    trans (interp-bind (h q) (λ r → expand (k r)) d)
          (expand-correct (k (proj₁ (answer q d))) (proj₂ (answer q d)))

  seq-expand : {A B : Set} (m : O.Free A) (n : O.Free B) (d : D)
             → EH.seq (expand m) (expand n) d ≡ OH.seq m n d
  seq-expand m n d =
    trans (cong (λ x → ((proj₁ x , proj₁ (EH.interp (expand n) (proj₂ x)))
                       , proj₂ (EH.interp (expand n) (proj₂ x))))
                (expand-correct m d))
          (cong (λ y → ((proj₁ (OH.interp m d) , proj₁ y) , proj₂ y))
                (expand-correct n (proj₂ (OH.interp m d))))

  -- THEOREM. Events interleaved arbitrarily = whole requests run in turn,
  -- whenever every event one side can perform is independent of every event
  -- the other side can perform.
  module Overlap
    (I : Ev → Ev → Set)
    (comm : (p q : Ev) → I p q → (d : D) →
        (proj₁ (step q (proj₂ (step p d))) ≡ proj₁ (step q d))
      × (proj₁ (step p (proj₂ (step q d))) ≡ proj₁ (step p d))
      × (proj₂ (step q (proj₂ (step p d))) ≡ proj₂ (step p (proj₂ (step q d)))))
    where
    open EH.Independent I comm

    events≡in-turn : {A B : Set} (s : List Bool) (m : O.Free A) (n : O.Free B) (d : D)
                   → Apart (expand m) (expand n)
                   → EH.par s (expand m) (expand n) d ≡ OH.seq m n d
    events≡in-turn s m n d ap =
      trans (apart⇒in-turn s (expand m) (expand n) d ap) (seq-expand m n d)

  -- THEOREM. Dropped at ANY event (including between start and finish),
  -- then rerun from the start: same result as one uninterrupted run, provided
  -- every event is stable under later repeats.
  cancel-anywhere : EH.Stable → {A : Set} (n : ℕ) (t : O.Free A) (d : D)
                  → OH.interp t (EH.cut n (expand t) d) ≡ OH.interp t d
  cancel-anywhere st n t d =
    trans (sym (expand-correct t (EH.cut n (expand t) d)))
          (trans (EH.cancel-then-retry st n (expand t) d) (expand-correct t d))

------------------------------------------------------------------------
-- The two-part handler is one instance: a request is  start ; I/O ; finish.

module TwoPart
  (Req : Set) (Resp : Req → Set) (D : Set)
  (Io Done : Req → Set)
  (start  : (q : Req) → D → Io q × D)
  (run    : (q : Req) → Io q → Done q)                 -- the I/O itself: pure, outside D
  (finish : (q : Req) → Done q → D → Resp q × D)
  where

  data Ev : Set where
    begin : Req → Ev
    end   : (q : Req) → Done q → Ev

  Out : Ev → Set
  Out (begin q) = Io q
  Out (end q _) = Resp q

  step : (e : Ev) → D → Out e × D
  step (begin q)   = start q
  step (end q x)   = finish q x

  module E′ = Requests Ev Out

  h : (q : Req) → E′.Free (Resp q)
  h q = E′.ask (begin q) (λ io → E′.ask (end q (run q io)) E′.pure)

  open Nested Req Resp Ev Out D step h public

------------------------------------------------------------------------
-- Instance: finish increments the state it is handed. Every schedule is safe.

module GoodCounter where
  open TwoPart ⊤ (λ _ → ⊤) ℕ (λ _ → ⊤) (λ _ → ⊤)
               (λ _ d → tt , d) (λ _ _ → tt) (λ _ _ d → tt , suc d)

  comm : EH.Commutes
  comm (begin tt)  (begin tt)  d = refl , refl , refl
  comm (begin tt)  (end tt tt) d = refl , refl , refl
  comm (end tt tt) (begin tt)  d = refl , refl , refl
  comm (end tt tt) (end tt tt) d = refl , refl , refl

  -- THEOREM.
  any-schedule : {A B : Set} (s : List Bool) (m : O.Free A) (n : O.Free B) (d : ℕ)
               → EH.par s (expand m) (expand n) d ≡ OH.seq m n d
  any-schedule s m n d =
    trans (EH.AnyOrder.together≡in-turn comm s (expand m) (expand n) d) (seq-expand m n d)

------------------------------------------------------------------------
-- Instance: start copies the count into the I/O, finish writes copy + 1.
-- Every value is plain data (Unaliased in Rust terms) and it still breaks.

module StaleCounter where
  open TwoPart ⊤ (λ _ → ⊤) ℕ (λ _ → ℕ) (λ _ → ℕ)
               (λ _ d → d , d) (λ _ s → s) (λ _ s _ → tt , suc s)

  one : O.Free ⊤
  one = O.ask tt O.pure

  -- THEOREM. Start left, start right, finish left, finish right: 1, not 2.
  lost-update : ¬ (EH.par (true ∷ false ∷ true ∷ false ∷ []) (expand one) (expand one) 0
                   ≡ OH.seq one one 0)
  lost-update ()

  -- ... and its events do not commute, which is exactly what `events≡in-turn` needs:
  -- a start after a finish reads 1, a start alone reads 0.
  not-independent : ¬ EH.Commutes
  not-independent c with proj₁ (proj₂ (c (begin tt) (end tt 0) 0))
  ... | ()
