{-# OPTIONS --without-K --safe #-}

-- CANCELLATION (designed, not built in the prototype).
--
-- Two sides. The LOGIC must not notice that an answer never arrives; the WORLD must not
-- notice that a request never ran.
--
--   dead-arrivals-invisible   logic side: an arrival that changes nothing and asks nothing
--                      when it comes (`Dead`: what an orphaned slot's answer is) can be
--                      removed from any log; the logic ends in the same state.
--   readonly⇒commute   world side: if every query leaves the world as it found it, queries
--                      commute. `ReadOnly` is the stronger tag.
--   orphan-readonly    a read-only request that is not run changes no later answer and not
--                      the world.
--   cancelled-exit     in the lattice: a stream with some arrivals removed is a part, not
--                      the whole (`Lattice.prefixG`, the crate's `SoFar`); the needs it
--                      meets are exactly those that do not need the whole.
--   QueryNotEnough.*   REFUTATION: an orphan that IS a query by the design's definition
--                      (it commutes with every query) and whose cancellation changes a
--                      later command's answer. "Commutes with queries" is too weak.
--   CommandOrphan.*    REFUTATION: cancelling an orphaned command changes a later answer.

module Cancel where

open import Base
open import Plans using (module Core)
open import Lattice using (T; _⇔_; SatE; prefixG; Need; need; refuses; needsWhole; needsTrunc; mustFinishN; canExitEarlyN; anyExitN)

------------------------------------------------------------------------
-- Logic side.

module Logic (S Arr Req : Set) (step : S → Arr → S × List Req) where

  stepS : S → Arr → S
  stepS s a = fst (step s a)

  -- The arrival changes nothing and asks nothing: nobody is waiting for it.
  Dead : S → Arr → Set
  Dead s a = (fst (step s a) ≡ s) × (snd (step s a) ≡ [])

  -- `Pruned s log log′`: log′ is log with some arrivals removed, each dead where it stood.
  data Pruned : S → List Arr → List Arr → Set where
    stop : ∀ {s} → Pruned s [] []
    keep : ∀ {s a l l′} → Pruned (stepS s a) l l′ → Pruned s (a ∷ l) (a ∷ l′)
    drop : ∀ {s a l l′} → Dead s a → Pruned s l l′ → Pruned s (a ∷ l) l′

  -- THEOREM. Removing dead arrivals from a log does not change where the logic ends.
  dead-arrivals-invisible : ∀ {s l l′} → Pruned s l l′ → feed stepS s l ≡ feed stepS s l′
  dead-arrivals-invisible stop = refl
  dead-arrivals-invisible (keep p) = dead-arrivals-invisible p
  dead-arrivals-invisible {s} {a ∷ l} (drop d p) =
    trans (cong (λ t → feed stepS t l) (fst d)) (dead-arrivals-invisible p)

------------------------------------------------------------------------
-- World side.

module World (Req Ans D : Set) (answer : Req → D → Ans × D) (isCmd : Req → Bool) where

  open Core Req Ans D answer isCmd

  ReadOnly : Req → Set
  ReadOnly q = ∀ d → nxt q d ≡ d

  -- THEOREM. Read-only queries commute.
  readonly⇒commute : (∀ q → isCmd q ≡ false → ReadOnly q) → QueriesCommute
  readonly⇒commute ro p q ep eq d =
      cong (ans p) (ro q eq d)
    , trans (ro q eq (nxt p d)) (cong (nxt p) (sym (ro q eq d)))

  -- THEOREM. Not running a read-only request: the later answers and the world are as if it ran.
  orphan-readonly : ∀ q → ReadOnly q → ∀ ss d
                  → finish (todo q ∷ ss) d ≡ (ans q d ∷ fst (finish ss d) , snd (finish ss d))
  orphan-readonly q ro ss d = cong (λ e → ans q d ∷ fst (finish ss e) , snd (finish ss e)) (ro d)

------------------------------------------------------------------------
-- The exit clause.

-- THEOREM. What a cancelled stream (a part of the arrivals: truncatable, not whole) meets:
-- exactly the needs that are not refused and do not need the whole.
cancelled-exit : ∀ n → SatE prefixG n ⇔ ((¬ T (refuses n)) × (¬ T (needsWhole n)))
cancelled-exit (need t false r) = (λ { (nr , _ , _) → nr , (λ ()) }) , (λ { (nr , _) → nr , (λ _ → tt) , (λ ()) })
cancelled-exit (need t true  r) = (λ { (nr , _ , w) → nr , (λ _ → w tt) }) , (λ { (nr , nw) → nr , (λ _ → tt) , (λ _ → nw tt) })

cancelled-meets-can-exit-early : SatE prefixG canExitEarlyN
cancelled-meets-can-exit-early = (λ ()) , (λ _ → tt) , (λ ())

cancelled-meets-any-exit : SatE prefixG anyExitN
cancelled-meets-any-exit = (λ ()) , (λ ()) , (λ ())

cancelled-refused-by-must-finish : ¬ SatE prefixG mustFinishN
cancelled-refused-by-must-finish (_ , _ , w) = w tt

------------------------------------------------------------------------
-- REFUTATION: "the orphan is a query" (commutes with queries) is not enough.

module QueryNotEnough where

  data Req : Set where Hit Report : Req

  -- `Hit` answers 0 and counts itself. `Report` gives the count.
  answer : Req → ℕ → ℕ × ℕ
  answer Hit    d = 0 , suc d
  answer Report d = d , d

  isCmd : Req → Bool
  isCmd Hit    = false      -- a query: it commutes with every query (itself)
  isCmd Report = true

  open Core Req ℕ ℕ answer isCmd

  hit-is-a-query : QueriesCommute
  hit-is-a-query Hit Hit _ _ d = refl , refl

  -- The plan started a `Hit` whose answer it never takes, then asks `Report`.
  with-orphan : finish (todos (Hit ∷ Report ∷ [])) 0 ≡ ((0 ∷ 1 ∷ []) , 1)
  with-orphan = refl

  orphan-cancelled : finish (todos (Report ∷ [])) 0 ≡ ((0 ∷ []) , 0)
  orphan-cancelled = refl
  -- `Report` answered 1 with the orphan and 0 without it.

  1≢0 : ¬ (1 ≡ 0)
  1≢0 ()

  hit-not-readonly : ¬ (∀ d → nxt Hit d ≡ d)
  hit-not-readonly ro = 1≢0 (ro 0)

------------------------------------------------------------------------
-- REFUTATION: an orphaned command.

module CommandOrphan where

  data Req : Set where Next Peek : Req

  answer : Req → ℕ → ℕ × ℕ
  answer Next d = d , suc d
  answer Peek d = d , d

  isCmd : Req → Bool
  isCmd Next = true
  isCmd Peek = false

  open Core Req ℕ ℕ answer isCmd

  with-orphan : finish (todos (Next ∷ Peek ∷ [])) 0 ≡ ((0 ∷ 1 ∷ []) , 1)
  with-orphan = refl

  orphan-cancelled : finish (todos (Peek ∷ [])) 0 ≡ ((0 ∷ []) , 0)
  orphan-cancelled = refl
