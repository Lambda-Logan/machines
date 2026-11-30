{-# OPTIONS --without-K --safe #-}

-- Two requests in flight, completion order, and cancellation, for the
-- request-tree model of `nonblocking` (module Requests / Handler).
--
-- Granularity (the rim): one `answer` is atomic. An interleaving is a
-- schedule of whole handler steps, not of await points inside a handler.

module Concurrent where

open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.List using (List; []; _∷_)
open import Data.Bool using (Bool; true; false)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

cong₃ : {A B C E : Set} (f : A → B → C → E) {a a′ : A} {b b′ : B} {c c′ : C}
      → a ≡ a′ → b ≡ b′ → c ≡ c′ → f a b c ≡ f a′ b′ c′
cong₃ f refl refl refl = refl

module Requests (Req : Set) (Resp : Req → Set) where

  data Free (A : Set) : Set where
    pure : A → Free A
    ask  : (q : Req) → (Resp q → Free A) → Free A

  module Handler (D : Set) (answer : (q : Req) → D → Resp q × D) where

    interp : {A : Set} → Free A → D → A × D
    interp (pure a)  d = a , d
    interp (ask q k) d = interp (k (proj₁ (answer q d))) (proj₂ (answer q d))

    -- InTurn: all of m, then all of n.
    seq : {A B : Set} → Free A → Free B → D → (A × B) × D
    seq m n d =
      (proj₁ (interp m d) , proj₁ (interp n (proj₂ (interp m d))))
      , proj₂ (interp n (proj₂ (interp m d)))

    -- Together: a schedule picks which side answers its next request.
    -- true = left, false = right. When the schedule runs out, or the
    -- picked side has finished, the rest runs in turn.
    par : {A B : Set} → List Bool → Free A → Free B → D → (A × B) × D
    par []          m         n         d = seq m n d
    par (true  ∷ s) (pure a)  n         d = seq (pure a) n d
    par (true  ∷ s) (ask q k) n         d =
      par s (k (proj₁ (answer q d))) n (proj₂ (answer q d))
    par (false ∷ s) m         (pure b)  d = seq m (pure b) d
    par (false ∷ s) m         (ask q k) d =
      par s m (k (proj₁ (answer q d))) (proj₂ (answer q d))

    -- Whole handler steps commute: any two requests, in either order, get
    -- the same responses and leave the same state. This is a condition on
    -- the HANDLER's transitions. It is stronger than a downstream consumer
    -- accepting AnyOrder, and it presupposes that a step is atomic.
    Commutes : Set
    Commutes = (p q : Req) (d : D) →
        (proj₁ (answer q (proj₂ (answer p d))) ≡ proj₁ (answer q d))
      × (proj₁ (answer p (proj₂ (answer q d))) ≡ proj₁ (answer p d))
      × (proj₂ (answer q (proj₂ (answer p d))) ≡ proj₂ (answer p (proj₂ (answer q d))))

    module AnyOrder (comm : Commutes) where

      -- One request slides past a whole tree.
      slide-val : {A : Set} (m : Free A) (q : Req) (d : D)
                → proj₁ (interp m (proj₂ (answer q d))) ≡ proj₁ (interp m d)
      slide-st  : {A : Set} (m : Free A) (q : Req) (d : D)
                → proj₂ (interp m (proj₂ (answer q d)))
                  ≡ proj₂ (answer q (proj₂ (interp m d)))
      slide-rsp : {A : Set} (m : Free A) (q : Req) (d : D)
                → proj₁ (answer q (proj₂ (interp m d))) ≡ proj₁ (answer q d)

      private
        -- interp (ask p k) after q  =  interp (k rp) after (p then q)
        hop : {A : Set} (p : Req) (k : Resp p → Free A) (q : Req) (d : D)
            → interp (ask p k) (proj₂ (answer q d))
              ≡ interp (k (proj₁ (answer p d))) (proj₂ (answer q (proj₂ (answer p d))))
        hop p k q d =
          cong₂ (λ r e → interp (k r) e)
                (proj₁ (proj₂ (comm p q d)))
                (sym (proj₂ (proj₂ (comm p q d))))

      slide-val (pure a)  q d = refl
      slide-val (ask p k) q d =
        trans (cong proj₁ (hop p k q d))
              (slide-val (k (proj₁ (answer p d))) q (proj₂ (answer p d)))

      slide-st (pure a)  q d = refl
      slide-st (ask p k) q d =
        trans (cong proj₂ (hop p k q d))
              (slide-st (k (proj₁ (answer p d))) q (proj₂ (answer p d)))

      slide-rsp (pure a)  q d = refl
      slide-rsp (ask p k) q d =
        trans (slide-rsp (k (proj₁ (answer p d))) q (proj₂ (answer p d)))
              (proj₁ (comm p q d))

      -- THEOREM. Every interleaving equals running in turn.
      together≡in-turn : {A B : Set} (s : List Bool) (m : Free A) (n : Free B) (d : D)
                       → par s m n d ≡ seq m n d
      together≡in-turn []          m         n         d = refl
      together≡in-turn (true  ∷ s) (pure a)  n         d = refl
      together≡in-turn (true  ∷ s) (ask q k) n         d =
        together≡in-turn s (k (proj₁ (answer q d))) n (proj₂ (answer q d))
      together≡in-turn (false ∷ s) m         (pure b)  d = refl
      together≡in-turn (false ∷ s) m         (ask q k) d =
        trans (together≡in-turn s m (k (proj₁ (answer q d))) (proj₂ (answer q d)))
              (cong₃ (λ a r e → (a , proj₁ (interp (k r) e)) , proj₂ (interp (k r) e))
                     (slide-val m q d)
                     (sym (slide-rsp m q d))
                     (slide-st m q d))

    -- Independence need not be global (Mazurkiewicz-style): only pairs
    -- related by I are required to commute.
    module Independent
      (I : Req → Req → Set)
      (comm : (p q : Req) → I p q → (d : D) →
          (proj₁ (answer q (proj₂ (answer p d))) ≡ proj₁ (answer q d))
        × (proj₁ (answer p (proj₂ (answer q d))) ≡ proj₁ (answer p d))
        × (proj₂ (answer q (proj₂ (answer p d))) ≡ proj₂ (answer p (proj₂ (answer q d)))))
      where

      -- every request the tree can make is independent of q
      data Clear (q : Req) {A : Set} : Free A → Set where
        pure : (a : A) → Clear q (pure a)
        ask  : {p : Req} {k : Resp p → Free A}
             → I p q → ((r : Resp p) → Clear q (k r)) → Clear q (ask p k)

      -- every request n can make is independent of every request m can make
      data Apart {A B : Set} (m : Free A) : Free B → Set where
        pure : (b : B) → Apart m (pure b)
        ask  : {q : Req} {k : Resp q → Free B}
             → Clear q m → ((r : Resp q) → Apart m (k r)) → Apart m (ask q k)

      advance : {A B : Set} {p : Req} {k : Resp p → Free A} {n : Free B}
              → Apart (ask p k) n → (r : Resp p) → Apart (k r) n
      advance (pure b)            r = pure b
      advance (ask (ask i c) f)   r = ask (c r) (λ r′ → advance (f r′) r)

      private
        hop : {A : Set} (p : Req) (k : Resp p → Free A) (q : Req) (d : D) → I p q
            → interp (ask p k) (proj₂ (answer q d))
              ≡ interp (k (proj₁ (answer p d))) (proj₂ (answer q (proj₂ (answer p d))))
        hop p k q d i =
          cong₂ (λ r e → interp (k r) e)
                (proj₁ (proj₂ (comm p q i d)))
                (sym (proj₂ (proj₂ (comm p q i d))))

      slide-val : {A : Set} (m : Free A) (q : Req) (d : D) → Clear q m
                → proj₁ (interp m (proj₂ (answer q d))) ≡ proj₁ (interp m d)
      slide-val (pure a)  q d (pure .a)  = refl
      slide-val (ask p k) q d (ask i c) =
        trans (cong proj₁ (hop p k q d i))
              (slide-val (k (proj₁ (answer p d))) q (proj₂ (answer p d)) (c (proj₁ (answer p d))))

      slide-st : {A : Set} (m : Free A) (q : Req) (d : D) → Clear q m
               → proj₂ (interp m (proj₂ (answer q d)))
                 ≡ proj₂ (answer q (proj₂ (interp m d)))
      slide-st (pure a)  q d (pure .a)  = refl
      slide-st (ask p k) q d (ask i c) =
        trans (cong proj₂ (hop p k q d i))
              (slide-st (k (proj₁ (answer p d))) q (proj₂ (answer p d)) (c (proj₁ (answer p d))))

      slide-rsp : {A : Set} (m : Free A) (q : Req) (d : D) → Clear q m
                → proj₁ (answer q (proj₂ (interp m d))) ≡ proj₁ (answer q d)
      slide-rsp (pure a)  q d (pure .a)  = refl
      slide-rsp (ask p k) q d (ask i c) =
        trans (slide-rsp (k (proj₁ (answer p d))) q (proj₂ (answer p d)) (c (proj₁ (answer p d))))
              (proj₁ (comm p q i d))

      -- THEOREM. Every interleaving of two computations whose requests are
      -- pairwise independent equals running them in turn.
      apart⇒in-turn : {A B : Set} (s : List Bool) (m : Free A) (n : Free B) (d : D)
                    → Apart m n → par s m n d ≡ seq m n d
      apart⇒in-turn []          m         n         d ap = refl
      apart⇒in-turn (true  ∷ s) (pure a)  n         d ap = refl
      apart⇒in-turn (true  ∷ s) (ask q k) n         d ap =
        apart⇒in-turn s (k (proj₁ (answer q d))) n (proj₂ (answer q d))
                      (advance ap (proj₁ (answer q d)))
      apart⇒in-turn (false ∷ s) m         (pure b)  d ap = refl
      apart⇒in-turn (false ∷ s) m         (ask q k) d (ask cl f) =
        trans (apart⇒in-turn s m (k (proj₁ (answer q d))) (proj₂ (answer q d))
                             (f (proj₁ (answer q d))))
              (cong₃ (λ a r e → (a , proj₁ (interp (k r) e)) , proj₂ (interp (k r) e))
                     (slide-val m q d cl)
                     (sym (slide-rsp m q d cl))
                     (slide-st m q d cl))

    -- Cancellation. `cut n t d` is the handler state left behind when the
    -- tree t is dropped after at most n answered requests.
    cut : {A : Set} → ℕ → Free A → D → D
    cut zero    t         d = d
    cut (suc n) (pure a)  d = d
    cut (suc n) (ask q k) d = cut n (k (proj₁ (answer q d))) (proj₂ (answer q d))

    data Reach : D → D → Set where
      here : {d : D} → Reach d d
      step : {d e : D} (q : Req) → Reach (proj₂ (answer q d)) e → Reach d e

    reach-cut : {A : Set} (n : ℕ) (t : Free A) (d : D) → Reach d (cut n t d)
    reach-cut zero    t         d = here
    reach-cut (suc n) (pure a)  d = here
    reach-cut (suc n) (ask q k) d =
      step q (reach-cut n (k (proj₁ (answer q d))) (proj₂ (answer q d)))

    -- The handler accepts Idempotent: once q has been answered, asking q
    -- again at ANY later state returns the same response and changes
    -- nothing. (On the state action this is x·w·x = x·w.)
    Stable : Set
    Stable = (q : Req) (d e : D) → Reach (proj₂ (answer q d)) e
           → answer q e ≡ (proj₁ (answer q d) , e)

    -- THEOREM. Drop the tree anywhere, run it again from the start:
    -- same result and same final state as one uninterrupted run.
    cancel-then-retry : Stable → {A : Set} (n : ℕ) (t : Free A) (d : D)
                      → interp t (cut n t d) ≡ interp t d
    cancel-then-retry st zero    t         d = refl
    cancel-then-retry st (suc n) (pure a)  d = refl
    cancel-then-retry st (suc n) (ask q k) d =
      trans (cong (λ p → interp (k (proj₁ p)) (proj₂ p))
                  (st q d (cut n (k (proj₁ (answer q d))) (proj₂ (answer q d)))
                      (reach-cut n (k (proj₁ (answer q d))) (proj₂ (answer q d)))))
            (cancel-then-retry st n (k (proj₁ (answer q d))) (proj₂ (answer q d)))

------------------------------------------------------------------------
-- Both hypotheses are needed: exhibited counterexamples.

module Counter where
  -- one request, "next ticket": returns the counter and bumps it
  open Requests ⊤ (λ _ → ℕ)
  open Handler ℕ (λ _ d → d , suc d)

  one : Free ℕ
  one = ask tt pure

  -- THEOREM. Without commutation an interleaving is observable.
  order-observable : ¬ (par (false ∷ []) one one 0 ≡ seq one one 0)
  order-observable ()

  -- THEOREM. Without stability a cancelled-then-retried run is observable.
  retry-observable : ¬ (interp one (cut 1 one 0) ≡ interp one 0)
  retry-observable ()

module Flips where
  -- "set the flag to b; tell me how many times it has flipped".
  -- Immediate repeats are no-ops (idempotent), later repeats are not.
  open import Data.Bool using (if_then_else_)
  open Requests Bool (λ _ → ℕ)

  eqb : Bool → Bool → Bool
  eqb true  true  = true
  eqb false false = true
  eqb _     _     = false

  answer : Bool → Bool × ℕ → ℕ × (Bool × ℕ)
  answer b (l , c) = if eqb b l then (c , (l , c)) else (suc c , (b , suc c))

  open Handler (Bool × ℕ) answer

  idempotent : (b : Bool) (d : Bool × ℕ)
             → answer b (proj₂ (answer b d)) ≡ (proj₁ (answer b d) , proj₂ (answer b d))
  idempotent true  (true  , c) = refl
  idempotent true  (false , c) = refl
  idempotent false (true  , c) = refl
  idempotent false (false , c) = refl

  two : Free ℕ
  two = ask true (λ _ → ask false pure)

  -- THEOREM. Idempotence alone does not give `cancel-then-retry`.
  idempotent-not-enough : ¬ (interp two (cut 2 two (false , 0)) ≡ interp two (false , 0))
  idempotent-not-enough ()

module TwoCounters where
  -- Two ticket counters behind one handler. Requests to DIFFERENT counters
  -- are independent; requests to the same counter are not.
  open Requests Bool (λ _ → ℕ)

  answer : (b : Bool) → ℕ × ℕ → ℕ × (ℕ × ℕ)
  answer true  d = proj₁ d , (suc (proj₁ d) , proj₂ d)
  answer false d = proj₂ d , (proj₁ d , suc (proj₂ d))

  open Handler (ℕ × ℕ) answer

  data Other : Bool → Bool → Set where
    tf : Other true false
    ft : Other false true

  open Independent Other (λ { .true .false tf d → refl , refl , refl
                            ; .false .true ft d → refl , refl , refl })

  left right : Free ℕ
  left  = ask true pure
  right = ask false pure

  -- THEOREM. `apart⇒in-turn` applies where `together≡in-turn` cannot.
  any-schedule : (s : List Bool) (d : ℕ × ℕ) → par s left right d ≡ seq left right d
  any-schedule s d =
    apart⇒in-turn s left right d (ask (ask tf (λ r → pure r)) (λ r → pure r))

  not-global : ¬ Commutes
  not-global c with proj₁ (c true true (0 , 0))
  ... | ()

-- NOTE: stale since `Refused` joined the order clause (`execution::FlatOrder`). With
-- `Refused` as a need, `Unordered::Requires` (ConsistentOrder ↦ Refused) IS the adjoint,
-- on every need but Per<AnyOrder, AnyOrder> (`Couplings.unordered-adjoint-except`). This
-- module shows only that the two-point chain without `Refused` has none.
module NoRequires where
  -- The Consistency clause as a two-point chain. N ≤ G reads "G satisfies N".
  data Clause : Set where
    any-order consistent : Clause

  data _≤_ : Clause → Clause → Set where
    same-any : any-order ≤ any-order
    same-con : consistent ≤ consistent
    weaker   : any-order ≤ consistent

  top : (c : Clause) → c ≤ consistent
  top any-order  = weaker
  top consistent = same-con

  -- A completion-order merge: whatever order comes in, AnyOrder goes out.
  merge-provides : Clause → Clause
  merge-provides _ = any-order

  -- THEOREM. No `Requires` is left adjoint to it; one direction of
  --   Requires N ≤ G  ⇔  N ≤ Provides G   already fails.
  no-requires : (requires : Clause → Clause)
              → ((N G : Clause) → requires N ≤ G → N ≤ merge-provides G)
              → ⊥
  no-requires requires sound with sound consistent consistent (top (requires consistent))
  ... | ()
