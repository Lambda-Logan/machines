{-# OPTIONS --without-K --safe #-}

-- `first!`, RECORDED RUNS AND REPLAY.
--
-- Model. Logic is any machine `step : S → ℕ × Ans → S × List Req` (a numbered arrival in,
-- new requests out). The world has state: `answer : Req → D → Ans × D`. The loop holds
-- the requests in flight; a schedule is any `List ℕ`, each element picking the position
-- (among those in flight) of the request that the world runs and answers now; a position
-- that does not exist is skipped. The arrivals, in the order they were given, are the log.
--
--   live-is-replay     for every machine, world and schedule: the logic's state after a
--                      live run is `feed` of the logic over the run's log. The world and the
--                      schedule reach the logic through the log and in no other way.
--   replay-determined  two live runs (different worlds, different schedules) with the same
--                      log leave the logic in the same state.
--   Example.*          `first!(a, b)` as a machine: two schedules, two results; two logs.
--                      So no schedule-independence theorem exists for it, and a recorded
--                      live run does NOT give "the same order on every run".
--
-- Not modelled: `Break`; the check in `replay` that each logged number was asked
-- (divergence detection); repeats in the log.

module Race where

open import Base

module Loop (S Req Ans D : Set)
            (step : S → ℕ × Ans → S × List Req)
            (answer : Req → D → Ans × D) where

  record Drv : Set where
    constructor drv
    field
      logic  : S
      flying : List (ℕ × Req)
      next   : ℕ
      world  : D
  open Drv

  number : ℕ → List Req → List (ℕ × Req)
  number n []       = []
  number n (r ∷ rs) = (n , r) ∷ number (suc n) rs

  -- Take the j-th element out of a list.
  pick : {X : Set} → ℕ → List X → Maybe (X × List X)
  pick j       []       = nothing
  pick zero    (x ∷ xs) = just (x , xs)
  pick (suc j) (x ∷ xs) = keep x (pick j xs)
    where
      keep : {X : Set} → X → Maybe (X × List X) → Maybe (X × List X)
      keep x nothing         = nothing
      keep x (just (y , ys)) = just (y , x ∷ ys)

  stepS : S → ℕ × Ans → S
  stepS s a = fst (step s a)

  -- One scheduled arrival: the new loop state, and what was logged (nothing or one arrival).
  arriveWith : Maybe ((ℕ × Req) × List (ℕ × Req)) → Drv → Drv × List (ℕ × Ans)
  arriveWith nothing                 σ = σ , []
  arriveWith (just ((n , r) , rest)) σ =
    drv (fst (step (logic σ) arr))
        (rest ++ number (next σ) (snd (step (logic σ) arr)))
        (next σ + length (snd (step (logic σ) arr)))
        (snd (answer r (world σ)))
    , arr ∷ []
    where arr = n , fst (answer r (world σ))

  arrive : ℕ → Drv → Drv × List (ℕ × Ans)
  arrive j σ = arriveWith (pick j (flying σ)) σ

  live : List ℕ → Drv → Drv × List (ℕ × Ans)
  live []       σ = σ , []
  live (j ∷ js) σ = fst (live js (fst (arrive j σ))) , snd (arrive j σ) ++ snd (live js (fst (arrive j σ)))

  -- Replay: the logic alone, over a log. No world, no schedule.
  replay : S → List (ℕ × Ans) → S
  replay = feed stepS

  arriveWith-replay : ∀ m σ → logic (fst (arriveWith m σ)) ≡ replay (logic σ) (snd (arriveWith m σ))
  arriveWith-replay nothing                 σ = refl
  arriveWith-replay (just ((n , r) , rest)) σ = refl

  -- THEOREM. A live run's result is the replay of its log.
  live-is-replay : ∀ js σ → logic (fst (live js σ)) ≡ replay (logic σ) (snd (live js σ))
  live-is-replay []       σ = refl
  live-is-replay (j ∷ js) σ =
    trans (live-is-replay js (fst (arrive j σ)))
    (trans (cong (λ s → replay s (snd (live js (fst (arrive j σ))))) (arriveWith-replay (pick j (flying σ)) σ))
           (sym (feed-++ stepS (logic σ) (snd (arrive j σ)) (snd (live js (fst (arrive j σ)))))))

-- THEOREM. The result is a function of the log: two live runs of the same logic, against any
-- two worlds under any two schedules, that wrote the same log, end in the same state.
replay-determined :
  {S Req Ans D D′ : Set} (step : S → ℕ × Ans → S × List Req)
  (answer : Req → D → Ans × D) (answer′ : Req → D′ → Ans × D′)
  → let module A = Loop S Req Ans D step answer
        module B = Loop S Req Ans D′ step answer′
    in ∀ js js′ (σ : A.Drv) (σ′ : B.Drv)
     → A.Drv.logic σ ≡ B.Drv.logic σ′
     → snd (A.live js σ) ≡ snd (B.live js′ σ′)
     → A.Drv.logic (fst (A.live js σ)) ≡ B.Drv.logic (fst (B.live js′ σ′))
replay-determined step answer answer′ js js′ σ σ′ e l =
  trans (A.live-is-replay js σ)
  (trans (cong₂ (feed (λ s a → fst (step s a))) e l) (sym (B.live-is-replay js′ σ′)))
  where
    module A = Loop _ _ _ _ step answer
    module B = Loop _ _ _ _ step answer′

------------------------------------------------------------------------
-- `first!(a, b)`: keep the first answer to arrive.

module Example where

  data Req : Set where A B : Req

  -- A world with no state: A answers 10, B answers 20. Both are queries; they commute.
  answer : Req → ⊤ → ℕ × ⊤
  answer A _ = 10 , tt
  answer B _ = 20 , tt

  first : Maybe ℕ → ℕ × ℕ → Maybe ℕ × List Req
  first nothing  (_ , a) = just a , []
  first (just x) _       = just x , []

  open Loop (Maybe ℕ) Req ℕ ⊤ first answer

  start : Drv
  start = drv nothing ((0 , A) ∷ (1 , B) ∷ []) 2 tt

  a-first b-first : List ℕ
  a-first = 0 ∷ 0 ∷ []      -- A's answer arrives, then B's
  b-first = 1 ∷ 0 ∷ []      -- B's answer arrives, then A's

  left-wins : Drv.logic (fst (live a-first start)) ≡ just 10
  left-wins = refl

  right-wins : Drv.logic (fst (live b-first start)) ≡ just 20
  right-wins = refl

  10≢20 : ¬ (_≡_ {A = Maybe ℕ} (just 10) (just 20))
  10≢20 ()

  -- REFUTATION of schedule-independence for `first!`.
  first-sees-schedule : ¬ (Drv.logic (fst (live a-first start)) ≡ Drv.logic (fst (live b-first start)))
  first-sees-schedule = 10≢20

  log-a : snd (live a-first start) ≡ (0 , 10) ∷ (1 , 20) ∷ []
  log-a = refl

  log-b : snd (live b-first start) ≡ (1 , 20) ∷ (0 , 10) ∷ []
  log-b = refl

  logs≢ : ¬ (_≡_ {A = List (ℕ × ℕ)} ((0 , 10) ∷ (1 , 20) ∷ []) ((1 , 20) ∷ (0 , 10) ∷ []))
  logs≢ ()

  -- REFUTATION: the order of a recorded live run is not "the same on every run". There is
  -- no reference list that every live log equals (the list corner is not given).
  recorded-not-consistent : ¬ (Σ (List (ℕ × ℕ)) (λ ref → ∀ js → snd (live js start) ≡ ref))
  recorded-not-consistent (ref , all) = logs≢ (trans (all a-first) (sym (all b-first)))
