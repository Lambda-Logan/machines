{-# OPTIONS --without-K --safe #-}

-- PROTOCOLS AS POLYNOMIALS: what is a theorem here, and where the Yoneda lemma is and is not.
--
-- Definitions (no claim): a protocol is a container `Pos ◁ Dir` (requests, and for each the
-- type of its answer); its extension `⟦ p ⟧ X = Σ r. (Ans r → X)`; a lens; `y^ A`; the free
-- monad `Free p A` (a plan with typed answers); a world with state; `run`.
--
-- Proved here:
--   yoneda-lens-*      lenses y^A → p are the elements of ⟦ p ⟧ A. Both round trips `refl`.
--   yoneda-nat         a NATURAL family (A → X) → ⟦ p ⟧ X is determined by its value at
--                      the identity. Naturality is a hypothesis: Agda cannot derive it.
--   only-apply         the case p = y: a natural family (A → X) → X is "apply to one fixed
--                      a". What a driver that is generic in the plan's result can do with a
--                      continuation is hand it one answer.
--   nat-is-lens        a natural family ⟦ p ⟧ X → ⟦ q ⟧ X is the action of a lens.
--   world-is-lens-*    a world without state (an answer for every request) is a lens p → y.
--   lambek-*           `out : Free p A → A ⊎ ⟦ p ⟧ (Free p A)` is inverse to the
--                      constructors: a plan IS a machine whose state is the rest of the plan.
--   moore-*            a lens S·y^S → q is a coalgebra S → ⟦ q ⟧ S (as the crate's `Yoneda.Machine`).
--   machine-runs-plan  a machine `S → A ⊎ ⟦ p ⟧ S` that simulates a plan, run by a loop
--                      with enough fuel against any world with state, gives the plan's result.
--   plan-machine       the plan as its own machine (state = remaining term) simulates itself.

module Poly where

open import Base

record Poly : Set₁ where
  constructor _◁_
  field
    Pos : Set
    Dir : Pos → Set
open Poly public

⟦_⟧ : Poly → Set → Set
⟦ p ⟧ X = Σ (Pos p) (λ i → Dir p i → X)

fmap : (p : Poly) {X Y : Set} → (X → Y) → ⟦ p ⟧ X → ⟦ p ⟧ Y
fmap p g (i , k) = i , (λ a → g (k a))

record Lens (p q : Poly) : Set where
  constructor lens
  field
    onPos : Pos p → Pos q
    onDir : (i : Pos p) → Dir q (onPos i) → Dir p i
open Lens public

-- The representable y^A, and y.
y^ : Set → Poly
y^ A = ⊤ ◁ (λ _ → A)

y : Poly
y = y^ ⊤

------------------------------------------------------------------------
-- Yoneda, at the level of lenses.

yoneda-lens-to : ∀ {A p} → Lens (y^ A) p → ⟦ p ⟧ A
yoneda-lens-to l = onPos l tt , onDir l tt

yoneda-lens-from : ∀ {A p} → ⟦ p ⟧ A → Lens (y^ A) p
yoneda-lens-from (i , k) = lens (λ _ → i) (λ _ → k)

yoneda-lens-to-from : ∀ {A p} (e : ⟦ p ⟧ A) → yoneda-lens-to {A} {p} (yoneda-lens-from e) ≡ e
yoneda-lens-to-from e = refl

yoneda-lens-from-to : ∀ {A p} (l : Lens (y^ A) p) → yoneda-lens-from (yoneda-lens-to l) ≡ l
yoneda-lens-from-to l = refl

------------------------------------------------------------------------
-- Yoneda, at the level of natural families.

Family : Set → Poly → Set₁
Family A p = (X : Set) → (A → X) → ⟦ p ⟧ X

Natural : ∀ {A p} → Family A p → Set₁
Natural {A} {p} α = (X Y : Set) (g : X → Y) (f : A → X) → α Y (g ∘ f) ≡ fmap p g (α X f)

-- THEOREM (Yoneda). A natural family is `fmap` of its value at the identity.
yoneda-nat : ∀ {A p} (α : Family A p) → Natural α → (X : Set) (f : A → X) → α X f ≡ fmap p f (α A id)
yoneda-nat {A} α nat X f = nat A X f id

-- COROLLARY (p = y, unpacked). A natural consumer of a continuation applies it to one answer.
only-apply : {A : Set} (α : (X : Set) → (A → X) → X)
           → ((X Y : Set) (g : X → Y) (f : A → X) → α Y (g ∘ f) ≡ g (α X f))
           → (X : Set) (k : A → X) → α X k ≡ k (α A id)
only-apply {A} α nat X k = nat A X k id

-- The action of a lens on extensions ...
act : ∀ {p q} → Lens p q → (X : Set) → ⟦ p ⟧ X → ⟦ q ⟧ X
act l X (i , k) = onPos l i , (λ b → k (onDir l i b))

-- ... and back: a natural family between extensions is the action of a lens.
toLens : ∀ {p q} → ((X : Set) → ⟦ p ⟧ X → ⟦ q ⟧ X) → Lens p q
toLens {p} α = lens (λ i → fst (α (Dir p i) (i , id))) (λ i → snd (α (Dir p i) (i , id)))

nat-is-lens : ∀ {p q} (α : (X : Set) → ⟦ p ⟧ X → ⟦ q ⟧ X)
            → ((X Y : Set) (g : X → Y) (e : ⟦ p ⟧ X) → α Y (fmap p g e) ≡ fmap q g (α X e))
            → (X : Set) (e : ⟦ p ⟧ X) → α X e ≡ act (toLens α) X e
nat-is-lens {p} α nat X (i , k) = nat (Dir p i) X k (i , id)

------------------------------------------------------------------------
-- Worlds.

-- No state: an answer for every request. A section of the protocol.
World₀ : Poly → Set
World₀ p = (r : Pos p) → Dir p r

world-is-lens-to : ∀ {p} → World₀ p → Lens p y
world-is-lens-to w = lens (λ _ → tt) (λ r _ → w r)

world-is-lens-from : ∀ {p} → Lens p y → World₀ p
world-is-lens-from l r = onDir l r tt

world-is-lens-to-from : ∀ {p} (l : Lens p y) → world-is-lens-to (world-is-lens-from l) ≡ l
world-is-lens-to-from l = refl

world-is-lens-from-to : ∀ {p} (w : World₀ p) → world-is-lens-from (world-is-lens-to w) ≡ w
world-is-lens-from-to w = refl

------------------------------------------------------------------------
-- Plans: the free monad of a protocol.

data Free (p : Poly) (A : Set) : Set where
  pure : A → Free p A
  ask  : (r : Pos p) → (Dir p r → Free p A) → Free p A

out : ∀ {p A} → Free p A → A ⊎ ⟦ p ⟧ (Free p A)
out (pure a)  = inl a
out (ask r k) = inr (r , k)

inn : ∀ {p A} → A ⊎ ⟦ p ⟧ (Free p A) → Free p A
inn (inl a)       = pure a
inn (inr (r , k)) = ask r k

-- THEOREM (Lambek, for this functor). The constructors and `out` are inverse.
lambek-inn-out : ∀ {p A} (t : Free p A) → inn (out t) ≡ t
lambek-inn-out (pure a)  = refl
lambek-inn-out (ask r k) = refl

lambek-out-inn : ∀ {p A} (x : A ⊎ ⟦ p ⟧ (Free p A)) → out (inn x) ≡ x
lambek-out-inn (inl a)       = refl
lambek-out-inn (inr (r , k)) = refl

------------------------------------------------------------------------
-- Moore machines: lens out of S·y^S = coalgebra.

module Moore (S : Set) (q : Poly) where
  selfy : Poly
  selfy = S ◁ (λ _ → S)

  moore-to : Lens selfy q → (S → ⟦ q ⟧ S)
  moore-to l s = onPos l s , onDir l s

  moore-from : (S → ⟦ q ⟧ S) → Lens selfy q
  moore-from c = lens (λ s → fst (c s)) (λ s → snd (c s))

  moore-from-to : (l : Lens selfy q) → moore-from (moore-to l) ≡ l
  moore-from-to l = refl

  moore-to-from : (c : S → ⟦ q ⟧ S) (s : S) → moore-to (moore-from c) s ≡ c s
  moore-to-from c s = refl

------------------------------------------------------------------------
-- Running: a plan against a world with state, and a machine by a loop with fuel.

module Run (p : Poly) (D : Set) (answer : (r : Pos p) → D → Dir p r × D) where

  run : {A : Set} → Free p A → D → A × D
  run (pure a)  d = a , d
  run (ask r k) d = run (k (fst (answer r d))) (snd (answer r d))

  -- How many requests the plan makes against this world from this state.
  asks : {A : Set} → Free p A → D → ℕ
  asks (pure a)  d = 0
  asks (ask r k) d = suc (asks (k (fst (answer r d))) (snd (answer r d)))

  module Machine (S A : Set) (step : S → A ⊎ ⟦ p ⟧ S) where

    -- The driver: step; if the machine asks, answer and resume. Fuel bounds the steps.
    mutual
      loop : ℕ → S → D → Maybe (A × D)
      loop zero    s d = nothing
      loop (suc n) s d = after n (step s) d

      after : ℕ → A ⊎ ⟦ p ⟧ S → D → Maybe (A × D)
      after n (inl a)       d = just (a , d)
      after n (inr (r , k)) d = loop n (k (fst (answer r d))) (snd (answer r d))

    -- `Sim s t`: the machine from state s does what the plan t says: stops with t's
    -- result, or asks t's request and, whatever the answer, goes on to simulate the rest.
    data Sim : S → Free p A → Set where
      sim-ret : ∀ {s a} → step s ≡ inl a → Sim s (pure a)
      sim-ask : ∀ {s r k k′} → step s ≡ inr (r , k′) → (∀ a → Sim (k′ a) (k a)) → Sim s (ask r k)

    -- THEOREM. A machine that simulates a plan, run with enough fuel, gives the plan's result
    -- and leaves the world as the plan does.
    machine-runs-plan : ∀ {s t} → Sim s t → ∀ d n → loop (suc (asks t d) + n) s d ≡ just (run t d)
    machine-runs-plan {s} (sim-ret e) d n = cong (λ x → after (0 + n) x d) e
    machine-runs-plan {s} {ask r k} (sim-ask e sims) d n =
      trans (cong (λ x → after (suc (asks (k (fst (answer r d))) (snd (answer r d))) + n) x d) e)
            (machine-runs-plan (sims (fst (answer r d))) (snd (answer r d)) n)

    sim-step : ∀ {s s′ t} → step s ≡ step s′ → Sim s′ t → Sim s t
    sim-step e (sim-ret e′)      = sim-ret (trans e e′)
    sim-step e (sim-ask e′ sims) = sim-ask (trans e e′) sims

  -- The plan as its own machine: the state is what is left of the plan.
  module PlanMachine (A : Set) where
    open Machine (Free p A) A out

    plan-machine : ∀ t → Sim t t
    plan-machine (pure a)  = sim-ret refl
    plan-machine (ask r k) = sim-ask refl (λ a → plan-machine (k a))

    plan-machine-runs : ∀ t d n → loop (suc (asks t d) + n) t d ≡ just (run t d)
    plan-machine-runs t = machine-runs-plan (plan-machine t)
