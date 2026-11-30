{-# OPTIONS --without-K --safe #-}

-- PLANS: GROUPS OF INDEPENDENT ASKS, `each!`, AND THE COMMAND BARRIER, against a world
-- WITH STATE, under every schedule.
--
-- Model. The world is `answer : Req → D → Ans × D`; one request is one atomic step (the
-- granularity of the crate's `Concurrent.agda`). Answers are one type `Ans`, as the
-- prototype's answer enum `Got` is (the typed protocol is in `Poly.agda`). A group is a
-- list of requests written before any of their answers is used: consecutive independent
-- `ask!`s, or one `each!`. Its slots are in program order; a slot is `todo r` or `got a`.
--
-- A schedule is any `List ℕ`: each element names a slot whose request the world runs now.
-- `fire` runs it only if the barrier discipline (`Cx::release`) has started it:
--     a query runs if every unanswered slot before it is a query;
--     a command runs if no slot before it is unanswered;
-- otherwise, or if the slot is answered already (a repeat) or does not exist, nothing
-- happens. When the schedule runs out, what is left runs in program order (`finish`).
-- Every complete run of the barrier discipline is `exec` of some schedule.
--
--   fire-finish        one scheduled step, then the rest in program order, is the whole
--                      in program order: ASSUMING queries commute with queries (`QC`).
--   exec-is-seq        so a group gives its answers (in program order) and leaves the world
--                      as the sequential run does, under every schedule.
--   plan-is-seq        so does a plan of groups, each continuation fed its group's answers.
--   commands-in-program-order   the commands reach the world in the order of the
--                      sequential run, under every schedule (same theorem, on the world
--                      that also logs its commands).
--   capped-is-seq      a cap on how many may run changes nothing.
--   queries-bag-level  IN THE LATTICE'S TERMS: `QC` makes the world, as a fold over the
--                      stream of query requests, a bag-level consumer (`Square.Laws.Commutes`).
--   Mislabelled.*      REFUTATION: a counter whose `Next` is declared a query. The plan
--                      (Next, Next) gives (1, 0) under one schedule and (0, 1) in program
--                      order (the prototype's test, `tests/plans.rs`). The world's STATE
--                      commutes there; its ANSWERS do not: the law has to cover both.

module Plans where

open import Base
import Square as Sq

not : Bool → Bool
not true  = false
not false = true

module Core (Req Ans D : Set) (answer : Req → D → Ans × D) (isCmd : Req → Bool) where

  ans : Req → D → Ans
  ans r d = fst (answer r d)

  nxt : Req → D → D
  nxt r d = snd (answer r d)

  data Slot : Set where
    todo : Req → Slot
    got  : Ans → Slot

  todos : List Req → List Slot
  todos []       = []
  todos (r ∷ rs) = todo r ∷ todos rs

  -- What is left, in program order. The answers come out in program order.
  finish : List Slot → D → List Ans × D
  finish []            d = [] , d
  finish (got a ∷ ss)  d = a ∷ fst (finish ss d) , snd (finish ss d)
  finish (todo r ∷ ss) d = ans r d ∷ fst (finish ss (nxt r d)) , snd (finish ss (nxt r d))

  -- The slot at the head: `clear` says no unanswered slot came before it.
  head-fire : (clear cmd : Bool) → Req → List Slot → D → List Slot × D
  head-fire false true  r ss d = todo r ∷ ss , d                -- a command behind a query: held
  head-fire false false r ss d = got (ans r d) ∷ ss , nxt r d
  head-fire true  _     r ss d = got (ans r d) ∷ ss , nxt r d

  mutual
    fire : (clear : Bool) → ℕ → List Slot → D → List Slot × D
    fire c j       []            d = [] , d
    fire c zero    (got a ∷ ss)  d = got a ∷ ss , d             -- answered already
    fire c zero    (todo r ∷ ss) d = head-fire c (isCmd r) r ss d
    fire c (suc j) (got a ∷ ss)  d = got a ∷ fst (fire c j ss d) , snd (fire c j ss d)
    fire c (suc j) (todo q ∷ ss) d = pass (isCmd q) q j ss d

    -- Going past an unanswered slot.
    pass : (cmd : Bool) → Req → ℕ → List Slot → D → List Slot × D
    pass true  q j ss d = todo q ∷ ss , d                       -- nothing starts behind a command
    pass false q j ss d = todo q ∷ fst (fire false j ss d) , snd (fire false j ss d)

  exec : List ℕ → List Slot → D → List Ans × D
  exec []       ss d = finish ss d
  exec (j ∷ js) ss d = exec js (fst (fire true j ss d)) (snd (fire true j ss d))

  -- A cap: only the first `cap` unanswered slots may run.
  lt : ℕ → ℕ → Bool
  lt _       zero    = false
  lt zero    (suc _) = true
  lt (suc m) (suc n) = lt m n

  todosBefore : ℕ → List Slot → ℕ
  todosBefore zero    _             = 0
  todosBefore (suc j) []            = 0
  todosBefore (suc j) (got _ ∷ ss)  = todosBefore j ss
  todosBefore (suc j) (todo _ ∷ ss) = suc (todosBefore j ss)

  gate : Bool → ℕ → List Slot → D → List Slot × D
  gate true  j ss d = fire true j ss d
  gate false j ss d = ss , d

  execCapped : ℕ → List ℕ → List Slot → D → List Ans × D
  execCapped cap []       ss d = finish ss d
  execCapped cap (j ∷ js) ss d =
    execCapped cap js (fst (gate (lt (todosBefore j ss) cap) j ss d)) (snd (gate (lt (todosBefore j ss) cap) j ss d))

  -- A plan: groups, each continuation given its group's answers in program order.
  data Plan (A : Set) : Set where
    done  : A → Plan A
    group : List Req → (List Ans → Plan A) → Plan A

  runSeq : {A : Set} → Plan A → D → A × D
  runSeq (done a)     d = a , d
  runSeq (group rs k) d = runSeq (k (fst (finish (todos rs) d))) (snd (finish (todos rs) d))

  -- One schedule per group; when the schedules run out, the rest is sequential.
  runConc : {A : Set} → List (List ℕ) → Plan A → D → A × D
  runConc σ        (done a)     d = a , d
  runConc []       (group rs k) d = runSeq (group rs k) d
  runConc (js ∷ σ) (group rs k) d =
    runConc σ (k (fst (exec js (todos rs) d))) (snd (exec js (todos rs) d))

  -- THE ASSUMPTION. Two queries, in either order, get the same answers and leave the same
  -- world. This is what the tag `query` claims.
  QueriesCommute : Set
  QueriesCommute = ∀ p q → isCmd p ≡ false → isCmd q ≡ false → ∀ d
                 → (ans p (nxt q d) ≡ ans p d) × (nxt q (nxt p d) ≡ nxt p (nxt q d))

  module Sound (QC : QueriesCommute) where

    -- A query q that runs before or after a `fire false` (which can only run a query):
    -- same slots, same world, same answer for q.
    mutual
      past : ∀ q → isCmd q ≡ false → ∀ j ss d
           → (fst (fire false j ss (nxt q d)) ≡ fst (fire false j ss d))
           × (snd (fire false j ss (nxt q d)) ≡ nxt q (snd (fire false j ss d)))
           × (ans q (snd (fire false j ss d)) ≡ ans q d)
      past q eq j       []            d = refl , refl , refl
      past q eq zero    (got a ∷ ss)  d = refl , refl , refl
      past q eq zero    (todo r ∷ ss) d = past-head q eq r (isCmd r) refl ss d
      past q eq (suc j) (got a ∷ ss)  d =
        cong (got a ∷_) (fst (past q eq j ss d)) , fst (snd (past q eq j ss d)) , snd (snd (past q eq j ss d))
      past q eq (suc j) (todo r ∷ ss) d = past-pass q eq r (isCmd r) j ss d

      past-head : ∀ q → isCmd q ≡ false → ∀ r b → isCmd r ≡ b → ∀ ss d
                → (fst (head-fire false b r ss (nxt q d)) ≡ fst (head-fire false b r ss d))
                × (snd (head-fire false b r ss (nxt q d)) ≡ nxt q (snd (head-fire false b r ss d)))
                × (ans q (snd (head-fire false b r ss d)) ≡ ans q d)
      past-head q eq r true  er ss d = refl , refl , refl
      past-head q eq r false er ss d =
          cong (λ a → got a ∷ ss) (fst (QC r q er eq d))
        , snd (QC q r eq er d)
        , fst (QC q r eq er d)

      past-pass : ∀ q → isCmd q ≡ false → ∀ r b j ss d
                → (fst (pass b r j ss (nxt q d)) ≡ fst (pass b r j ss d))
                × (snd (pass b r j ss (nxt q d)) ≡ nxt q (snd (pass b r j ss d)))
                × (ans q (snd (pass b r j ss d)) ≡ ans q d)
      past-pass q eq r true  j ss d = refl , refl , refl
      past-pass q eq r false j ss d =
        cong (todo r ∷_) (fst (past q eq j ss d)) , fst (snd (past q eq j ss d)) , snd (snd (past q eq j ss d))

    cons-fin : Ans → List Ans × D → List Ans × D
    cons-fin a p = a ∷ fst p , snd p

    -- THEOREM. One scheduled step changes nothing that the sequential run can see.
    mutual
      fire-finish : ∀ c j ss d → finish (fst (fire c j ss d)) (snd (fire c j ss d)) ≡ finish ss d
      fire-finish c j       []            d = refl
      fire-finish c zero    (got a ∷ ss)  d = refl
      fire-finish c zero    (todo r ∷ ss) d = head-finish c (isCmd r) r ss d
      fire-finish c (suc j) (got a ∷ ss)  d = cong (cons-fin a) (fire-finish c j ss d)
      fire-finish c (suc j) (todo q ∷ ss) d = pass-finish q (isCmd q) refl j ss d

      head-finish : ∀ c b r ss d → finish (fst (head-fire c b r ss d)) (snd (head-fire c b r ss d)) ≡ finish (todo r ∷ ss) d
      head-finish false true  r ss d = refl
      head-finish false false r ss d = refl
      head-finish true  true  r ss d = refl
      head-finish true  false r ss d = refl

      pass-finish : ∀ q b → isCmd q ≡ b → ∀ j ss d
                  → finish (fst (pass b q j ss d)) (snd (pass b q j ss d)) ≡ finish (todo q ∷ ss) d
      pass-finish q true  eq j ss d = refl
      pass-finish q false eq j ss d =
        trans (cong (λ a → cons-fin a (finish ss′ (nxt q d′))) (snd (snd (past q eq j ss d))))
              (cong (cons-fin (ans q d))
                    (trans (cong (finish ss′) (sym (fst (snd (past q eq j ss d)))))
                    (trans (cong (λ z → finish z (snd (fire false j ss (nxt q d)))) (sym (fst (past q eq j ss d))))
                           (fire-finish false j ss (nxt q d)))))
        where
          ss′ = fst (fire false j ss d)
          d′  = snd (fire false j ss d)

    -- THEOREM (product independence and the barrier, one group). Under every schedule the
    -- answers, in program order, and the world left behind, are the sequential run's.
    exec-is-seq : ∀ js ss d → exec js ss d ≡ finish ss d
    exec-is-seq []       ss d = refl
    exec-is-seq (j ∷ js) ss d = trans (exec-is-seq js _ _) (fire-finish true j ss d)

    -- THEOREM (a whole plan).
    plan-is-seq : {A : Set} (σ : List (List ℕ)) (p : Plan A) (d : D) → runConc σ p d ≡ runSeq p d
    plan-is-seq σ        (done a)     d = refl
    plan-is-seq []       (group rs k) d = refl
    plan-is-seq (js ∷ σ) (group rs k) d =
      trans (cong (λ z → runConc σ (k (fst z)) (snd z)) (exec-is-seq js (todos rs) d))
            (plan-is-seq σ (k (fst (finish (todos rs) d))) (snd (finish (todos rs) d)))

    -- THEOREM (`Capped`). A cap only refuses some of the schedule's steps.
    gate-finish : ∀ b j ss d → finish (fst (gate b j ss d)) (snd (gate b j ss d)) ≡ finish ss d
    gate-finish true  j ss d = fire-finish true j ss d
    gate-finish false j ss d = refl

    capped-is-seq : ∀ cap js ss d → execCapped cap js ss d ≡ finish ss d
    capped-is-seq cap []       ss d = refl
    capped-is-seq cap (j ∷ js) ss d =
      trans (capped-is-seq cap js _ _) (gate-finish (lt (todosBefore j ss) cap) j ss d)

    -- IN THE LATTICE'S TERMS. The world is a consumer of the stream of requests. Between
    -- barriers that stream has no fixed order (a bag). `QC` says the world's state, as a
    -- fold over query requests, keeps the bag corner's law.
    Query : Set
    Query = Σ Req (λ r → isCmd r ≡ false)

    worldStep : D → Query → D
    worldStep d (r , _) = nxt r d

    queries-bag-level : Sq.Laws.Commutes worldStep
    queries-bag-level d (p , ep) (q , eq) = snd (QC p q ep eq d)

------------------------------------------------------------------------
-- Commands reach the world in program order: the same theorem, for the world that logs them.

module Logged (Req Ans D : Set) (answer : Req → D → Ans × D) (isCmd : Req → Bool) where

  module Base′ = Core Req Ans D answer isCmd

  note : Bool → Req → List Req → List Req
  note true  r log = r ∷ log
  note false r log = log

  answer′ : Req → D × List Req → Ans × (D × List Req)
  answer′ r (d , log) = fst (answer r d) , (snd (answer r d) , note (isCmd r) r log)

  open Core Req Ans (D × List Req) answer′ isCmd public

  -- The commands the world ran, newest first.
  commandLog : {A : Set} → A × (D × List Req) → List Req
  commandLog (_ , (_ , log)) = log

  note-query : ∀ r log → isCmd r ≡ false → note (isCmd r) r log ≡ log
  note-query r log e = cong (λ b → note b r log) e

  QC′ : Base′.QueriesCommute → QueriesCommute
  QC′ QC p q ep eq (d , log) =
      fst (QC p q ep eq d)
    , cong₂ _,_ (snd (QC p q ep eq d))
                (trans (note-query q _ eq) (trans (note-query p log ep)
                (sym (trans (note-query p _ ep) (note-query q log eq)))))

  -- THEOREM. Under every schedule the world ran the same commands, in the same order, as
  -- the sequential run: program order.
  commands-in-program-order : Base′.QueriesCommute → {A : Set} (σ : List (List ℕ)) (p : Plan A) (d : D)
                            → commandLog (runConc σ p (d , [])) ≡ commandLog (runSeq p (d , []))
  commands-in-program-order QC σ p d = cong commandLog (Sound.plan-is-seq (QC′ QC) σ p (d , []))

------------------------------------------------------------------------
-- REFUTATION. A command declared a query.

module Mislabelled where

  data Req : Set where Next Peek : Req

  -- A counter: `Next` gives the count and adds one; `Peek` gives the count.
  answer : Req → ℕ → ℕ × ℕ
  answer Next d = d , suc d
  answer Peek d = d , d

  -- The right tags, and the wrong ones.
  right wrong : Req → Bool
  right Next = true
  right Peek = false
  wrong _    = false

  module R = Core Req ℕ ℕ answer right
  module W = Core Req ℕ ℕ answer wrong

  -- let a = ask!(Next); let b = ask!(Next); (a, b)
  two : List Req
  two = Next ∷ Next ∷ []

  -- The schedule "the second request runs first".
  second-first : List ℕ
  second-first = 1 ∷ []

  in-program-order : W.finish (W.todos two) 0 ≡ ((0 ∷ 1 ∷ []) , 2)
  in-program-order = refl

  wrong-tag-reorders : W.exec second-first (W.todos two) 0 ≡ ((1 ∷ 0 ∷ []) , 2)
  wrong-tag-reorders = refl

  right-tag-holds : R.exec second-first (R.todos two) 0 ≡ ((0 ∷ 1 ∷ []) , 2)
  right-tag-holds = refl

  01≢10 : ¬ (_≡_ {A = List ℕ × ℕ} ((0 ∷ 1 ∷ []) , 2) ((1 ∷ 0 ∷ []) , 2))
  01≢10 ()

  -- So no theorem `exec ≡ finish` holds for the wrong tags ...
  wrong-tag-visible : ¬ (W.exec second-first (W.todos two) 0 ≡ W.finish (W.todos two) 0)
  wrong-tag-visible e = 01≢10 (sym e)

  -- ... and the assumption fails for them, as it must:
  0≢1 : ¬ (1 ≡ 0)
  0≢1 ()

  wrong-tag-not-commuting : ¬ W.QueriesCommute
  wrong-tag-not-commuting QC = 0≢1 (fst (QC Next Next refl refl 0))

  -- ... although the world's STATE does commute under every pair of requests. The bag law
  -- on the state alone (`Square.Laws.Commutes`) is not enough: answers are outputs.
  state-commutes : Sq.Laws.Commutes (λ d r → snd (answer r d))
  state-commutes d Next Next = refl
  state-commutes d Next Peek = refl
  state-commutes d Peek Next = refl
  state-commutes d Peek Peek = refl

  -- With the right tags the assumption holds (the only query is `Peek`).
  right-tag-commuting : R.QueriesCommute
  right-tag-commuting Peek Peek _ _ d = refl , refl
