{-# OPTIONS --without-K --safe #-}

-- THE IN-ORDER ADAPTER (`effects-proto::Ordered`, `Reorder`, `map_async`), with feedback
-- and a window, against every arrival schedule.
--
-- Model. Logic is `step : S → T → S × List R` (an answer in, new requests out: the crate's
-- `BlackboxMachine` without `Break`). The world is a FUNCTION `w : R → T` (module
-- parameter: the answer to a request does not depend on when it runs). A schedule is any
-- `List ℕ`: each element says "an answer tagged with this number arrives now". Any
-- order, any repeats, numbers never asked, numbers already given back: all are schedules.
-- The bin is honest by construction: the arrival tagged n carries `w` of the request that
-- was numbered n (a slot remembers its request). A slot carries its own number; Rust
-- finds it by offset from `head`, which is the same slot while numbers are consecutive
-- (not proved here; it is a representation choice).
--
--   run-ref            for EVERY schedule, what the logic is given is a prefix of the FIFO
--                      reference run, and the state left is the reference's state there.
--   ordered-prefix     ... so: given ≡ ref (length given).
--   ordered-whole      if nothing is left asked or waiting, given is the whole reference run.
--   head-waiting       after every arrival, the adapter waits on its oldest request only:
--                      a stall, never a wrong order.
--   map-async-is-map   no feedback, every number occurs in the schedule: given ≡ map w rs.

open import Base

module Ordered (S T R : Set) (step : S → T → S × List R) (w : R → T) (window : ℕ) where

infixl 6 _∸_
_∸_ : ℕ → ℕ → ℕ
m     ∸ zero  = m
zero  ∸ suc n = zero
suc m ∸ suc n = m ∸ n

-- A slot: its number, its request, and whether its answer has arrived.
Slot : Set
Slot = ℕ × (R × Bool)

reqs : List Slot → List R
reqs []                 = []
reqs ((n , r , b) ∷ ss) = r ∷ reqs ss

reqs-++ : ∀ xs ys → reqs (xs ++ ys) ≡ reqs xs ++ reqs ys
reqs-++ []                 ys = refl
reqs-++ ((n , r , b) ∷ xs) ys = cong (r ∷_) (reqs-++ xs ys)

-- `Reorder::put`: an arrival marks the slot with its number; a second one changes nothing;
-- one for no slot (never asked, or given back already) is dropped.
mark : ℕ → List Slot → List Slot
mark i []                 = []
mark i ((n , r , b) ∷ ss) = (n , r , (b or eqℕ i n)) ∷ mark i ss

reqs-mark : ∀ i ss → reqs (mark i ss) ≡ reqs ss
reqs-mark i []                 = refl
reqs-mark i ((n , r , b) ∷ ss) = cong (r ∷_) (reqs-mark i ss)

-- `while let Some(t) = answers.take() { give(t) }`: give the logic every answer that is
-- now at the head, in order; collect what it asks.
record Drained : Set where
  constructor drained
  field
    given : List T
    logic : S
    rest  : List Slot
    new   : List R
open Drained

drain : S → List Slot → Drained
drain s []                     = drained [] s [] []
drain s ((n , r , false) ∷ ss) = drained [] s ((n , r , false) ∷ ss) []
drain s ((n , r , true)  ∷ ss) =
  drained (w r ∷ given d) (logic d) (rest d) (snd (step s (w r)) ++ new d)
  where d = drain (fst (step s (w r))) ss

-- `ask`: number waiting requests and put them in flight, while there is room.
record Filled : Set where
  constructor filled
  field
    add  : List Slot
    left : List R
    nxt  : ℕ
open Filled

fill : ℕ → ℕ → List R → Filled
fill zero    n q       = filled [] q n
fill (suc k) n []      = filled [] [] n
fill (suc k) n (r ∷ q) = filled ((n , r , false) ∷ add f) (left f) (nxt f)
  where f = fill k (suc n) q

fill-reqs : ∀ k n q → reqs (add (fill k n q)) ++ left (fill k n q) ≡ q
fill-reqs zero    n q       = refl
fill-reqs (suc k) n []      = refl
fill-reqs (suc k) n (r ∷ q) = cong (r ∷_) (fill-reqs k (suc n) q)

record St : Set where
  constructor st
  field
    logicOf : S
    slots   : List Slot      -- asked, not yet given back, oldest first
    waiting : List R         -- produced by the logic, not yet asked (the window is full)
    next    : ℕ
open St

-- The FIFO queue the adapter stands for.
queue : St → List R
queue σ = reqs (slots σ) ++ waiting σ

arrive : ℕ → St → List T × St
arrive i σ = given d , st (logic d) (rest d ++ add f) (left f) (nxt f)
  where
    d = drain (logicOf σ) (mark i (slots σ))
    f = fill (window ∸ length (rest d)) (next σ) (waiting σ ++ new d)

run : List ℕ → St → List T × St
run []      σ = [] , σ
run (i ∷ is) σ = fst (arrive i σ) ++ fst (run is (snd (arrive i σ))) , snd (run is (snd (arrive i σ)))

------------------------------------------------------------------------
-- The reference: one request at a time, oldest first. `ref n` is its first n answers.

ref : ℕ → S → List R → List T
ref zero    s q       = []
ref (suc n) s []      = []
ref (suc n) s (r ∷ q) = w r ∷ ref n (fst (step s (w r))) (q ++ snd (step s (w r)))

ref-[] : ∀ n s → ref n s [] ≡ []
ref-[] zero    s = refl
ref-[] (suc n) s = refl

drain-ref : ∀ s ss n q
          → ref (length (given (drain s ss)) + n) s (reqs ss ++ q)
            ≡ given (drain s ss) ++ ref n (logic (drain s ss)) (reqs (rest (drain s ss)) ++ (q ++ new (drain s ss)))
drain-ref s []                     n q = cong (ref n s) (sym (++-[] q))
drain-ref s ((m , r , false) ∷ ss) n q = cong (λ z → ref n s (r ∷ reqs ss ++ z)) (sym (++-[] q))
drain-ref s ((m , r , true)  ∷ ss) n q =
  cong (w r ∷_)
    (trans (cong (ref (length (given d) + n) s₁) (++-assoc (reqs ss) q new₁))
    (trans (drain-ref s₁ ss n (q ++ new₁))
           (cong (λ z → given d ++ ref n (logic d) (reqs (rest d) ++ z)) (++-assoc q new₁ (new d)))))
  where
    s₁   = fst (step s (w r))
    new₁ = snd (step s (w r))
    d    = drain s₁ ss

arrive-ref : ∀ i σ n
           → ref (length (fst (arrive i σ)) + n) (logicOf σ) (queue σ)
             ≡ fst (arrive i σ) ++ ref n (logicOf (snd (arrive i σ))) (queue (snd (arrive i σ)))
arrive-ref i σ n =
  trans (cong (λ z → ref (length (given d) + n) (logicOf σ) (z ++ waiting σ)) (sym (reqs-mark i (slots σ))))
  (trans (drain-ref (logicOf σ) (mark i (slots σ)) n (waiting σ))
         (cong (λ z → given d ++ ref n (logic d) z)
               (sym (trans (cong (_++ left f) (reqs-++ (rest d) (add f)))
                    (trans (++-assoc (reqs (rest d)) (reqs (add f)) (left f))
                           (cong (reqs (rest d) ++_) (fill-reqs (window ∸ length (rest d)) (next σ) (waiting σ ++ new d))))))))
  where
    d = drain (logicOf σ) (mark i (slots σ))
    f = fill (window ∸ length (rest d)) (next σ) (waiting σ ++ new d)

-- THEOREM (every schedule). `ref`, run for as many steps as were given and n more, is what
-- was given, followed by n steps of `ref` from the state the adapter is left in.
run-ref : ∀ is σ n
        → ref (length (fst (run is σ)) + n) (logicOf σ) (queue σ)
          ≡ fst (run is σ) ++ ref n (logicOf (snd (run is σ))) (queue (snd (run is σ)))
run-ref []       σ n = refl
run-ref (i ∷ is) σ n =
  trans (cong (λ k → ref k (logicOf σ) (queue σ))
              (trans (cong (_+ n) (length-++ g gs)) (+-assoc (length g) (length gs) n)))
  (trans (arrive-ref i σ (length gs + n))
  (trans (cong (g ++_) (run-ref is (snd (arrive i σ)) n))
         (sym (++-assoc g gs _))))
  where
    g  = fst (arrive i σ)
    gs = fst (run is (snd (arrive i σ)))

-- COROLLARY. For every schedule, what the logic was given is a prefix of the reference run.
ordered-prefix : ∀ is σ → fst (run is σ) ≡ ref (length (fst (run is σ))) (logicOf σ) (queue σ)
ordered-prefix is σ =
  sym (trans (cong (λ k → ref k (logicOf σ) (queue σ)) (sym (+-zero (length (fst (run is σ))))))
      (trans (run-ref is σ 0) (++-[] _)))

-- COROLLARY. If nothing is left in flight or waiting, the reference run ends there too:
-- what was given is the whole of it.
ordered-whole : ∀ is σ → queue (snd (run is σ)) ≡ []
              → ∀ n → ref (length (fst (run is σ)) + n) (logicOf σ) (queue σ) ≡ fst (run is σ)
ordered-whole is σ e n =
  trans (run-ref is σ n)
  (trans (cong (λ z → fst (run is σ) ++ ref n (logicOf (snd (run is σ))) z) e)
  (trans (cong (fst (run is σ) ++_) (ref-[] n _)) (++-[] _)))

------------------------------------------------------------------------
-- The adapter waits only on its oldest request.

HeadWaiting : List Slot → Set
HeadWaiting []                = ⊤
HeadWaiting ((n , r , b) ∷ _) = b ≡ false

drain-head : ∀ s ss → HeadWaiting (rest (drain s ss))
drain-head s []                     = tt
drain-head s ((n , r , false) ∷ ss) = refl
drain-head s ((n , r , true)  ∷ ss) = drain-head (fst (step s (w r))) ss

fill-head : ∀ k n q → HeadWaiting (add (fill k n q))
fill-head zero    n q       = tt
fill-head (suc k) n []      = tt
fill-head (suc k) n (r ∷ q) = refl

head-++ : ∀ xs ys → HeadWaiting xs → HeadWaiting ys → HeadWaiting (xs ++ ys)
head-++ []                 ys _ h = h
head-++ ((n , r , b) ∷ xs) ys h _ = h

head-waiting : ∀ i σ → HeadWaiting (slots (snd (arrive i σ)))
head-waiting i σ = head-++ (rest d) _ (drain-head (logicOf σ) (mark i (slots σ)))
                           (fill-head (window ∸ length (rest d)) (next σ) (waiting σ ++ new d))
  where d = drain (logicOf σ) (mark i (slots σ))

------------------------------------------------------------------------
-- No feedback (`map_async`): the logic asks nothing, every request is in flight.

number : ℕ → List R → List Slot
number n []       = []
number n (r ∷ rs) = (n , r , false) ∷ number (suc n) rs

reqs-number : ∀ n rs → reqs (number n rs) ≡ rs
reqs-number n []       = refl
reqs-number n (r ∷ rs) = cong (r ∷_) (reqs-number (suc n) rs)

number-head : ∀ n rs → HeadWaiting (number n rs)
number-head n []       = tt
number-head n (r ∷ rs) = refl

-- Every slot has arrived, or its number is still to come in the schedule.
Covered : List ℕ → List Slot → Set
Covered is = All (λ { (n , r , b) → (n ∈ is) ⊎ (b ≡ true) })

module NoFeedback (noask : ∀ s t → snd (step s t) ≡ []) where

  drain-new : ∀ s ss → new (drain s ss) ≡ []
  drain-new s []                     = refl
  drain-new s ((n , r , false) ∷ ss) = refl
  drain-new s ((n , r , true)  ∷ ss) =
    trans (cong (_++ new (drain (fst (step s (w r))) ss)) (noask s (w r))) (drain-new _ ss)

  fill-none : ∀ k n q → q ≡ [] → (add (fill k n q) ≡ []) × (left (fill k n q) ≡ [])
  fill-none zero    n .[] refl = refl , refl
  fill-none (suc k) n .[] refl = refl , refl

  mark-covered : ∀ i is ss → Covered (i ∷ is) ss → Covered is (mark i ss)
  mark-covered i is [] [] = []
  mark-covered i is ((n , r , b) ∷ ss) (inl here ∷ cs) =
    inr (trans (cong (b or_) (eqℕ-refl n)) (or-true b)) ∷ mark-covered i is ss cs
  mark-covered i is ((n , r , b) ∷ ss) (inl (there m) ∷ cs) = inl m ∷ mark-covered i is ss cs
  mark-covered i is ((n , r , b) ∷ ss) (inr refl ∷ cs)      = inr refl ∷ mark-covered i is ss cs

  drain-covered : ∀ is s ss → Covered is ss → Covered is (rest (drain s ss))
  drain-covered is s [] [] = []
  drain-covered is s ((n , r , false) ∷ ss) cs       = cs
  drain-covered is s ((n , r , true)  ∷ ss) (_ ∷ cs) = drain-covered is _ ss cs

  ++-nil : ∀ {xs ys : List Slot} (P : List Slot → Set) → ys ≡ [] → P xs → P (xs ++ ys)
  ++-nil {xs} P refl p = subst P (sym (++-[] xs)) p

  false≢true : false ≡ true → ⊥
  false≢true ()

  -- Every number that was asked occurs in the schedule: nothing is left.
  complete : ∀ is σ → waiting σ ≡ [] → HeadWaiting (slots σ) → Covered is (slots σ)
           → queue (snd (run is σ)) ≡ []
  complete [] (st s [] .[] nx) refl h c = refl
  complete [] (st s ((n , r , b) ∷ ss) .[] nx) refl h (inl () ∷ _)
  complete [] (st s ((n , r , .true) ∷ ss) .[] nx) refl h (inr refl ∷ _) with false≢true (sym h)
  ... | ()
  complete (i ∷ is) σ e h c =
    complete is (snd (arrive i σ)) (snd none) (head-waiting i σ)
             (++-nil (Covered is) (fst none) (drain-covered is _ _ (mark-covered i is (slots σ) c)))
    where
      d    = drain (logicOf σ) (mark i (slots σ))
      none = fill-none (window ∸ length (rest d)) (next σ) (waiting σ ++ new d)
                       (trans (cong (_++ new d) e) (drain-new (logicOf σ) (mark i (slots σ))))

  ref-noask : ∀ rs k s → ref (length rs + k) s rs ≡ map w rs
  ref-noask []       k s = ref-[] k s
  ref-noask (r ∷ rs) k s =
    cong (w r ∷_) (trans (cong (ref (length rs + k) _) (trans (cong (rs ++_) (noask s (w r))) (++-[] rs)))
                         (ref-noask rs k _))

  -- All of `rs` in flight, numbered from n.
  start : S → ℕ → List R → St
  start s n rs = st s (number n rs) [] (n + length rs)

  -- THEOREM (`map_async` is `map`). Whatever the order, however many repeats or strays: if
  -- every number asked occurs in the schedule, the answers given are `map w rs`.
  map-async-is-map : ∀ s n rs is → All (λ slot → fst slot ∈ is) (number n rs)
                   → fst (run is (start s n rs)) ≡ map w rs
  map-async-is-map s n rs is cov =
    trans (sym (ordered-whole is σ₀ (complete is σ₀ refl (number-head n rs) (cover (number n rs) cov)) (length rs)))
    (trans (cong (λ k → ref k s (queue σ₀)) (+-comm (length g) (length rs)))
    (trans (cong (ref (length rs + length g) s) (trans (++-[] _) (reqs-number n rs)))
           (ref-noask rs (length g) s)))
    where
      σ₀ = start s n rs
      g  = fst (run is σ₀)
      cover : ∀ ss → All (λ slot → fst slot ∈ is) ss → Covered is ss
      cover [] [] = []
      cover ((m , r , b) ∷ ss) (p ∷ ps) = inl p ∷ cover ss ps
