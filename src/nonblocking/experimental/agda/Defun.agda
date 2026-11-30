{-# OPTIONS --without-K --safe #-}

-- "THE STATE IS DATA": a first-order machine for straight-line plans with branches.
--
-- A plan term `Free p A` holds functions (its continuations). The machine below holds none:
-- its state is a piece of code (a finite tree of expressions) and an environment (a list of
-- values). Its step function is ONE fixed function; resuming after an answer is "push the
-- answer on the environment and move to the next instruction". This is defunctionalization
-- of the continuation `Ans r → Plan`: the closure is (code, environment), `apply` is `step`.
--
--   code-simulates     the machine from (c, ρ) simulates the plan term `decode c ρ`.
--   code-runs          so the loop, with enough fuel, gives the term's result, for every world.
--   eq-sound           the state can be compared: a Bool test that is sound (true ⇒ equal),
--                      given such tests for expressions and values. A term's continuation
--                      cannot be compared at all.
--
-- What the parameters assume: every answer can be stored as a value of ONE type `Val`
-- (`store`); requests, results and conditions are computed from the environment by
-- expressions drawn from first-order types. No loops and no calls: `step` is defined by
-- structural recursion on the code.

open import Base
open import Poly

module Defun
  (p : Poly) (A : Set)
  (Val : Set) (store : (r : Pos p) → Dir p r → Val)
  (ReqE RetE CondE : Set)
  (evalReq  : ReqE → List Val → Pos p)
  (evalRet  : RetE → List Val → A)
  (evalCond : CondE → List Val → Bool)
  where

data Code : Set where
  ret    : RetE → Code                      -- return a value computed from the environment
  ask    : ReqE → Code → Code               -- one request; its answer is pushed
  branch : CondE → Code → Code → Code       -- `if`

State : Set
State = Code × List Val

choose : {X : Set} → Bool → X → X → X
choose true  a b = a
choose false a b = b

-- The machine. First-order: (code, environment) in; a result, or a request and the state
-- to resume from for each answer.
step′ : Code → List Val → A ⊎ ⟦ p ⟧ State
step′ (ret e)          ρ = inl (evalRet e ρ)
step′ (ask e c)        ρ = inr (evalReq e ρ , (λ a → c , store (evalReq e ρ) a ∷ ρ))
step′ (branch e c₁ c₂) ρ = choose (evalCond e ρ) (step′ c₁ ρ) (step′ c₂ ρ)

step : State → A ⊎ ⟦ p ⟧ State
step (c , ρ) = step′ c ρ

-- The plan term the code stands for.
decode : Code → List Val → Free p A
decode (ret e)          ρ = pure (evalRet e ρ)
decode (ask e c)        ρ = Free.ask (evalReq e ρ) (λ a → decode c (store (evalReq e ρ) a ∷ ρ))
decode (branch e c₁ c₂) ρ = choose (evalCond e ρ) (decode c₁ ρ) (decode c₂ ρ)

module _ (D : Set) (answer : (r : Pos p) → D → Dir p r × D) where
  open Run p D answer
  open Machine State A step

  choose-sim : ∀ b c₁ c₂ ρ → Sim (c₁ , ρ) (decode c₁ ρ) → Sim (c₂ , ρ) (decode c₂ ρ)
             → (x : A ⊎ ⟦ p ⟧ State) → x ≡ choose b (step′ c₁ ρ) (step′ c₂ ρ)
             → (s : State) → step s ≡ x → Sim s (choose b (decode c₁ ρ) (decode c₂ ρ))
  choose-sim true  c₁ c₂ ρ s₁ s₂ x e s es = sim-step (trans es e) s₁
  choose-sim false c₁ c₂ ρ s₁ s₂ x e s es = sim-step (trans es e) s₂

  -- THEOREM. The first-order machine simulates the term.
  code-simulates : ∀ c ρ → Sim (c , ρ) (decode c ρ)
  code-simulates (ret e)          ρ = sim-ret refl
  code-simulates (ask e c)        ρ = sim-ask refl (λ a → code-simulates c (store (evalReq e ρ) a ∷ ρ))
  code-simulates (branch e c₁ c₂) ρ =
    choose-sim (evalCond e ρ) c₁ c₂ ρ (code-simulates c₁ ρ) (code-simulates c₂ ρ)
               (step′ (branch e c₁ c₂) ρ) refl (branch e c₁ c₂ , ρ) refl

  -- COROLLARY. Running the machine is interpreting the plan.
  code-runs : ∀ c ρ d n → loop (suc (asks (decode c ρ) d) + n) (c , ρ) d ≡ just (run (decode c ρ) d)
  code-runs c ρ = machine-runs-plan (code-simulates c ρ)

------------------------------------------------------------------------
-- The state can be compared.

module Comparable
  (eqReq : ReqE → ReqE → Bool) (eqRet : RetE → RetE → Bool) (eqCond : CondE → CondE → Bool) (eqVal : Val → Val → Bool)
  (eqReq-sound  : ∀ a b → eqReq a b ≡ true → a ≡ b)
  (eqRet-sound  : ∀ a b → eqRet a b ≡ true → a ≡ b)
  (eqCond-sound : ∀ a b → eqCond a b ≡ true → a ≡ b)
  (eqVal-sound  : ∀ a b → eqVal a b ≡ true → a ≡ b)
  where

  _&_ : Bool → Bool → Bool
  true  & b = b
  false & b = false

  &-split : ∀ a b → (a & b) ≡ true → (a ≡ true) × (b ≡ true)
  &-split true  b e = refl , e
  &-split false b ()

  eqCode : Code → Code → Bool
  eqCode (ret e)        (ret e′)          = eqRet e e′
  eqCode (ask e c)      (ask e′ c′)       = eqReq e e′ & eqCode c c′
  eqCode (branch e a b) (branch e′ a′ b′) = eqCond e e′ & (eqCode a a′ & eqCode b b′)
  eqCode _              _                 = false

  eqEnv : List Val → List Val → Bool
  eqEnv []      []      = true
  eqEnv (v ∷ ρ) (u ∷ σ) = eqVal v u & eqEnv ρ σ
  eqEnv _       _       = false

  eqState : State → State → Bool
  eqState (c , ρ) (c′ , ρ′) = eqCode c c′ & eqEnv ρ ρ′

  cong₃ : {X Y Z W : Set} (f : X → Y → Z → W) {x x′ : X} {y y′ : Y} {z z′ : Z}
        → x ≡ x′ → y ≡ y′ → z ≡ z′ → f x y z ≡ f x′ y′ z′
  cong₃ f refl refl refl = refl

  eqCode-sound : ∀ c c′ → eqCode c c′ ≡ true → c ≡ c′
  eqCode-sound (ret e) (ret e′) q = cong ret (eqRet-sound e e′ q)
  eqCode-sound (ask e c) (ask e′ c′) q =
    cong₂ ask (eqReq-sound e e′ (fst (&-split _ _ q))) (eqCode-sound c c′ (snd (&-split _ _ q)))
  eqCode-sound (branch e a b) (branch e′ a′ b′) q =
    cong₃ branch (eqCond-sound e e′ (fst (&-split _ _ q)))
                 (eqCode-sound a a′ (fst (&-split (eqCode a a′) (eqCode b b′) (snd (&-split (eqCond e e′) _ q)))))
                 (eqCode-sound b b′ (snd (&-split (eqCode a a′) (eqCode b b′) (snd (&-split (eqCond e e′) _ q)))))
  eqCode-sound (ret _) (ask _ _) ()
  eqCode-sound (ret _) (branch _ _ _) ()
  eqCode-sound (ask _ _) (ret _) ()
  eqCode-sound (ask _ _) (branch _ _ _) ()
  eqCode-sound (branch _ _ _) (ret _) ()
  eqCode-sound (branch _ _ _) (ask _ _) ()

  eqEnv-sound : ∀ ρ σ → eqEnv ρ σ ≡ true → ρ ≡ σ
  eqEnv-sound []      []      q = refl
  eqEnv-sound (v ∷ ρ) (u ∷ σ) q =
    cong₂ _∷_ (eqVal-sound v u (fst (&-split _ _ q))) (eqEnv-sound ρ σ (snd (&-split _ _ q)))
  eqEnv-sound []      (_ ∷ _) ()
  eqEnv-sound (_ ∷ _) []      ()

  -- THEOREM. Two states the test calls equal are equal.
  eq-sound : ∀ s s′ → eqState s s′ ≡ true → s ≡ s′
  eq-sound (c , ρ) (c′ , ρ′) q =
    cong₂ _,_ (eqCode-sound c c′ (fst (&-split _ _ q))) (eqEnv-sound ρ ρ′ (snd (&-split _ _ q)))
