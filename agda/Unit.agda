{-# OPTIONS --without-K --safe #-}

-- WITH A UNIT / WITHOUT A UNIT: ONE ADJUNCTION, AT TWO LEVELS.
--
-- Level 1, summaries (states that merge).  `Maybe S` is the free monoid on the semigroup
-- `S`: the left adjoint of "forget the unit".
--   ∙?-unitˡ ∙?-unitʳ ∙?-assoc     `Option<S>` is a monoid whenever `S` merges
--   lift-hom lift-unit lift-extends lift-unique
--                                  its universal property
--   reduce-hom                     `Reduce<S>` is a semigroup homomorphism out of the
--                                  non-empty lists (the free semigroup)
--   reduce-is-accumulate-option    `Reduce<S>` is `FoldFrom(None::<S>)` after `Some ∘ from`
--   reduce-agrees-with-accumulate  for a state with a unit, the two folds agree (non-empty)
--   accumulate-is-reduce-or-unit   ... and the fold from the unit is `run`, or the unit
--
-- Level 2, machines (a state stepped by items; no merge).  A `Machine` is steps with a
-- map `first` that makes the state from the first item.  A machine with a start is steps
-- with a chosen state.  `Maybe` is again the left adjoint of the forgetful direction.
--   run-is-lifted-fold             `run` is `fold` of the lifted machine, from `nothing`
--   extend-hom restrict-hom restrict-extend extend-restrict
--                                  the adjunction: maps out of the lifted machine into a
--                                  machine with a start ARE maps of machines into it
--   fold-is-run-or-empty           for a machine with a start that keeps the law, `fold` is
--                                  `run`, or the footnote of the start when there is no item
--   law-iff-singletons             the law "first x = next start x" is exactly: `run` and
--                                  `fold` agree on every one-item stream
--   one-fold-none one-fold-held one-fold-unit
--                                  ONE fold, on `Maybe State`; `run`, the fold from a held
--                                  state, and the fold from the unit are its three starts
--   same-from-held                 `Reduce` and `FoldFrom` (same steps) are one fold from
--                                  any state; they differ only from `nothing`
--   through-is-lifted              with yields and stops: `iter::Through` (an `Option` of
--                                  the state, held by the driver) yields what `run` yields
--
-- The two levels meet:
--   lift-commutes                  the lifted machine of a summary is the machine of the
--                                  lifted summary
--
-- Where the identifications stop:
--   lift-not-idempotent            lifting a machine that has a start adds a state: `nothing`
--                                  and `just start` differ, and the counit sends both to it
--   no-start-for-head              the first item, kept: no state before it exists for every
--                                  item type, so a required start forces `Maybe`
--   seed-is-not-a-unit             a seeded machine from the type's unit gives another answer
--   seeded-no-merge                a seeded machine's answers have no merge: it is an action
--                                  at a point, not a homomorphism (so not a `Reduce`)
--   law-broken-visible             a machine that breaks the law: `run` and the fold from the
--                                  start disagree on a one-item stream

module Unit where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc; _+_; _*_) renaming (Nat to ℕ)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Bool using (Bool; true; false)

infixr 5 _++_
infixr 2 _×_

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

data Maybe (A : Set) : Set where
  nothing : Maybe A
  just    : A → Maybe A

sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

_++_ : {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

-- The state after eating `xs`, starting from `s` (the action of the stream on the state).
feed : {S A : Set} → (S → A → S) → S → List A → S
feed step s []       = s
feed step s (x ∷ xs) = feed step (step s x) xs

------------------------------------------------------------------------
-- LEVEL 1.  A semigroup, and its free unit.

module FreeUnit {S : Set} (_∙_ : S → S → S)
                (assoc : ∀ x y z → (x ∙ y) ∙ z ≡ x ∙ (y ∙ z)) where

  -- `impl MutatedBy<Option<S>> for Option<S>`: `None` changes nothing.
  _∙?_ : Maybe S → Maybe S → Maybe S
  nothing ∙? y       = y
  just x  ∙? nothing = just x
  just x  ∙? just y  = just (x ∙ y)

  ∙?-unitˡ : ∀ m → nothing ∙? m ≡ m
  ∙?-unitˡ m = refl

  ∙?-unitʳ : ∀ m → m ∙? nothing ≡ m
  ∙?-unitʳ nothing  = refl
  ∙?-unitʳ (just x) = refl

  ∙?-assoc : ∀ a b c → (a ∙? b) ∙? c ≡ a ∙? (b ∙? c)
  ∙?-assoc nothing  b        c        = refl
  ∙?-assoc (just x) nothing  c        = refl
  ∙?-assoc (just x) (just y) nothing  = refl
  ∙?-assoc (just x) (just y) (just z) = cong just (assoc x y z)

  -- `just` keeps the merge: `S` sits inside `Option<S>`.
  just-hom : ∀ x y → just (x ∙ y) ≡ just x ∙? just y
  just-hom x y = refl

  -- The universal property.  Any map of `S` into a monoid that keeps the merge extends,
  -- in exactly one way, to a map of `Maybe S` that keeps the merge and the unit.
  module Universal {M : Set} (_⊕_ : M → M → M) (e : M)
                   (unitˡ : ∀ m → e ⊕ m ≡ m) (unitʳ : ∀ m → m ⊕ e ≡ m)
                   (h : S → M) (h-hom : ∀ x y → h (x ∙ y) ≡ h x ⊕ h y) where

    lift : Maybe S → M
    lift nothing  = e
    lift (just x) = h x

    lift-unit : lift nothing ≡ e
    lift-unit = refl

    lift-extends : ∀ x → lift (just x) ≡ h x
    lift-extends x = refl

    lift-hom : ∀ a b → lift (a ∙? b) ≡ lift a ⊕ lift b
    lift-hom nothing  b        = sym (unitˡ (lift b))
    lift-hom (just x) nothing  = sym (unitʳ (h x))
    lift-hom (just x) (just y) = h-hom x y

    lift-unique : (k : Maybe S → M) → k nothing ≡ e → (∀ x → k (just x) ≡ h x)
                → ∀ m → k m ≡ lift m
    lift-unique k k-unit k-ext nothing  = k-unit
    lift-unique k k-unit k-ext (just x) = k-ext x

  -- The two folds of `fold.rs` into a state that eats an item as it merges the item's
  -- summary: `s.eat(t) = s.eat(S::from(t))`, as the `summary!` macro defines it.
  module Folds {A : Set} (from : A → S) where

    eat : S → A → S
    eat s a = s ∙ from a

    -- `Reduce<S>`: from the first item.  Its input is a non-empty list, `x` then `xs`.
    reduce : A → List A → S
    reduce x xs = feed eat (from x) xs

    -- `FoldFrom(None::<S>)` over the items mapped through `Some ∘ from`.
    eat? : Maybe S → A → Maybe S
    eat? m a = m ∙? just (from a)

    accumulate? : List A → Maybe S
    accumulate? xs = feed eat? nothing xs

    feed-just : ∀ s xs → feed eat? (just s) xs ≡ just (feed eat s xs)
    feed-just s []       = refl
    feed-just s (x ∷ xs) = feed-just (s ∙ from x) xs

    reduce-is-accumulate-option : ∀ x xs → accumulate? (x ∷ xs) ≡ just (reduce x xs)
    reduce-is-accumulate-option x xs = feed-just (from x) xs

    nothing-of-nothing : accumulate? [] ≡ nothing
    nothing-of-nothing = refl

    -- Continuing from `s` is merging `s` with the reduction of what follows.
    continue : ∀ s y ys → feed eat s (y ∷ ys) ≡ s ∙ reduce y ys
    continue s y []       = refl
    continue s y (z ∷ ys) =
      trans (continue (s ∙ from y) z ys)
            (trans (assoc s (from y) (reduce z ys))
                   (cong (s ∙_) (sym (continue (from y) z ys))))

    -- `Reduce<S>` is a semigroup homomorphism: non-empty `x ∷ xs` followed by non-empty
    -- `y ∷ ys` reduces to the merge of the two reductions.
    reduce-hom : ∀ x xs y ys → reduce x (xs ++ y ∷ ys) ≡ reduce x xs ∙ reduce y ys
    reduce-hom x xs y ys = trans (feed-++ (from x) xs) (continue (reduce x xs) y ys)
      where
      feed-++ : ∀ s xs → feed eat s (xs ++ y ∷ ys) ≡ feed eat (feed eat s xs) (y ∷ ys)
      feed-++ s []       = refl
      feed-++ s (z ∷ zs) = feed-++ (s ∙ from z) zs

    -- A state that also has a unit: `FoldFrom(S::unit())`, from the unit.
    module WithUnit (e : S) (unitˡ : ∀ x → e ∙ x ≡ x) where

      accumulate : List A → S
      accumulate xs = feed eat e xs

      -- `reduce_and_collect_agree`, for every non-empty stream.
      reduce-agrees-with-accumulate : ∀ x xs → accumulate (x ∷ xs) ≡ reduce x xs
      reduce-agrees-with-accumulate x xs = cong (λ s → feed eat s xs) (unitˡ (from x))

      -- The counit: an `Option` of a state that has a unit collapses onto it.
      ε : Maybe S → S
      ε nothing  = e
      ε (just s) = s

      -- The fold from the unit is the fold from the first item, or the unit.
      accumulate-is-reduce-or-unit : ∀ xs → accumulate xs ≡ ε (accumulate? xs)
      accumulate-is-reduce-or-unit []       = refl
      accumulate-is-reduce-or-unit (x ∷ xs) =
        trans (reduce-agrees-with-accumulate x xs)
              (sym (cong ε (reduce-is-accumulate-option x xs)))

------------------------------------------------------------------------
-- LEVEL 2.  Machines: steps on a state, with no merge.  Yields and stops come last.

-- `Machine`: the first item makes the state.
record Machine (A : Set) : Set₁ where
  field
    State : Set
    first : A → State
    next  : State → A → State

-- A machine with a state before any item.
record Started (A : Set) : Set₁ where
  field
    State : Set
    start : State
    next  : State → A → State

-- The forgetful direction: a machine with a start is a machine, whose first step is the
-- next step from the start.  (`Machine::fold`'s law says a machine is of this form.)
U : {A : Set} → Started A → Machine A
U P = record { State = Started.State P ; first = Started.next P (Started.start P) ; next = Started.next P }

-- The free direction: any machine gains a start as a `Maybe`; `nothing` before any item.
-- This is the `Option<M::State>` that `iter::Through` holds.
Lift : {A : Set} → Machine A → Started A
Lift M = record { State = Maybe (Machine.State M) ; start = nothing ; next = step? }
  where
  step? : Maybe (Machine.State M) → _ → Maybe (Machine.State M)
  step? nothing  a = just (Machine.first M a)
  step? (just s) a = just (Machine.next M s a)

-- `Machine::fold_wrapped`: nothing for no items; else the first item makes the state.
run : {A : Set} (M : Machine A) → List A → Maybe (Machine.State M)
run M []       = nothing
run M (x ∷ xs) = just (feed (Machine.next M) (Machine.first M x) xs)

-- `Machine::fold`: from the start.
fold : {A : Set} (P : Started A) → List A → Started.State P
fold P xs = feed (Started.next P) (Started.start P) xs

lifted-just : {A : Set} (M : Machine A) (s : Machine.State M) (xs : List A)
            → feed (Started.next (Lift M)) (just s) xs ≡ just (feed (Machine.next M) s xs)
lifted-just M s []       = refl
lifted-just M s (x ∷ xs) = lifted-just M (Machine.next M s x) xs

-- `run` is `fold`, in the lifted machine.
run-is-lifted-fold : {A : Set} (M : Machine A) (xs : List A) → run M xs ≡ fold (Lift M) xs
run-is-lifted-fold M []       = refl
run-is-lifted-fold M (x ∷ xs) = sym (lifted-just M (Machine.first M x) xs)

-- Maps.  A map of machines keeps `first` and `next`; a map of started machines keeps
-- `start` and `next`.
record _⇒_ {A : Set} (M N : Machine A) : Set where
  field
    map        : Machine.State M → Machine.State N
    keeps-first : ∀ a → map (Machine.first M a) ≡ Machine.first N a
    keeps-next  : ∀ s a → map (Machine.next M s a) ≡ Machine.next N (map s) a

record _⇒•_ {A : Set} (P Q : Started A) : Set where
  field
    map         : Started.State P → Started.State Q
    keeps-start : map (Started.start P) ≡ Started.start Q
    keeps-next  : ∀ s a → map (Started.next P s a) ≡ Started.next Q (map s) a

module Adjunction {A : Set} (M : Machine A) (Q : Started A) where
  open _⇒_
  open _⇒•_

  -- From a map of machines `M ⇒ U Q` to a map of started machines `Lift M ⇒• Q`.
  extend : M ⇒ U Q → Lift M ⇒• Q
  extend g = record { map = k ; keeps-start = refl ; keeps-next = k-next }
    where
    k : Maybe (Machine.State M) → Started.State Q
    k nothing  = Started.start Q
    k (just s) = map g s
    k-next : ∀ m a → k (Started.next (Lift M) m a) ≡ Started.next Q (k m) a
    k-next nothing  a = keeps-first g a
    k-next (just s) a = keeps-next g s a

  -- And back: restrict along `just`.
  restrict : Lift M ⇒• Q → M ⇒ U Q
  restrict k = record
    { map         = λ s → map k (just s)
    ; keeps-first = λ a → trans (keeps-next k nothing a)
                                (cong (λ q → Started.next Q q a) (keeps-start k))
    ; keeps-next  = λ s a → keeps-next k (just s) a
    }

  -- The two are inverse, on the maps of states.
  restrict-extend : (g : M ⇒ U Q) → ∀ s → map (restrict (extend g)) s ≡ map g s
  restrict-extend g s = refl

  extend-restrict : (k : Lift M ⇒• Q) → ∀ m → map (extend (restrict k)) m ≡ map k m
  extend-restrict k nothing  = sym (keeps-start k)
  extend-restrict k (just s) = refl

-- The counit at a started machine: `nothing` is the start.
module Counit {A : Set} (P : Started A) where
  open Started P

  ε : Maybe State → State
  ε nothing  = start
  ε (just s) = s

  -- `fold` is `run` (of the same steps, the first taken from the start), or the start:
  -- a stream is no items, or a first item and the rest.
  fold-is-run-or-empty : ∀ xs → fold P xs ≡ ε (run (U P) xs)
  fold-is-run-or-empty []       = refl
  fold-is-run-or-empty (x ∷ xs) = refl

  -- With a footnote: the answer for no items is the footnote of the start, and that is
  -- all a start adds to `run`.
  module _ {F : Set} (end : State → F) where
    answer? : Maybe State → F
    answer? nothing  = end start
    answer? (just s) = end s

    fold-footnote : ∀ xs → end (fold P xs) ≡ answer? (run (U P) xs)
    fold-footnote []       = refl
    fold-footnote (x ∷ xs) = refl

-- THE LAW.  A machine `M` and a start `s₀` for its steps.  "`first x` is `next s₀ x`" holds
-- exactly when `run` and the fold from `s₀` agree on every one-item stream; then they
-- agree on every stream with an item.
module Law {A : Set} (M : Machine A) (s₀ : Machine.State M) where
  open Machine M

  P : Started A
  P = record { State = State ; start = s₀ ; next = next }

  law⇒agree : (∀ x → first x ≡ next s₀ x) → ∀ x xs → run M (x ∷ xs) ≡ just (fold P (x ∷ xs))
  law⇒agree law x xs = cong (λ s → just (feed next s xs)) (law x)

  just-injective : {x y : State} → just x ≡ just y → x ≡ y
  just-injective refl = refl

  law-iff-singletons₁ : (∀ x → first x ≡ next s₀ x) → ∀ x → run M (x ∷ []) ≡ just (fold P (x ∷ []))
  law-iff-singletons₁ law x = law⇒agree law x []

  law-iff-singletons₂ : (∀ x → run M (x ∷ []) ≡ just (fold P (x ∷ []))) → ∀ x → first x ≡ next s₀ x
  law-iff-singletons₂ agree x = just-injective (agree x)

------------------------------------------------------------------------
-- ONE FOLD, THREE STARTING POINTS.  The one fold is the action of the stream on
-- `Maybe State` (the lifted machine).  Its starting points are `nothing` and `just s`; the
-- unit is a `just s` that the type supplies.  "Without a unit" and "with a unit" are then
-- which starting point is used, not which fold.
module OneFold {A : Set} (M : Machine A) where
  open Machine M

  fold? : Maybe State → List A → Maybe State
  fold? = feed (Started.next (Lift M))

  -- From `nothing`: `Machine::fold_wrapped`.  The answer is in a `Maybe`.
  one-fold-none : ∀ xs → fold? nothing xs ≡ run M xs
  one-fold-none xs = sym (run-is-lifted-fold M xs)

  -- From a state the caller gives: it stays a state, so the `Maybe` is dropped, and
  -- `first` is never used.
  one-fold-held : ∀ s xs → fold? (just s) xs ≡ just (feed next s xs)
  one-fold-held = lifted-just M

  -- From the unit `e`, for a machine whose first step is its next step from `e`: the
  -- same answers as from `nothing` wherever there is an item, and `e` where there is none.
  one-fold-unit : (e : State) → (∀ x → first x ≡ next e x)
                → ∀ xs → feed next e xs ≡ Counit.ε (record { State = State ; start = e ; next = next }) (fold? nothing xs)
  one-fold-unit e law []       = refl
  one-fold-unit e law (x ∷ xs) =
    trans (cong (λ s → feed next s xs) (sym (law x)))
          (sym (cong (Counit.ε (record { State = State ; start = e ; next = next }))
                     (lifted-just M (first x) xs)))

-- Two machines with the same steps (`Reduce<S>` and `FoldFrom(S::unit())`: both `eat`) are the
-- same fold from every state; they differ only from `nothing`, where `first` is used.
module SameSteps {A S : Set} (next : S → A → S) (first₁ first₂ : A → S) where
  M₁ M₂ : Machine A
  M₁ = record { State = S ; first = first₁ ; next = next }
  M₂ = record { State = S ; first = first₂ ; next = next }

  same-from-held : ∀ s xs → OneFold.fold? M₁ (just s) xs ≡ OneFold.fold? M₂ (just s) xs
  same-from-held s xs = trans (lifted-just M₁ s xs) (sym (lifted-just M₂ s xs))

------------------------------------------------------------------------
-- With yields and stops: `first_step` and `next_step` give `Continue(y)` or `Break`.

data Flow (Y : Set) : Set where
  go   : Y → Flow Y
  stop : Flow Y

module Stepping {A Y : Set} {S : Set}
                (first : A → S × Flow Y) (next : S → A → S × Flow Y) where

  -- What a driver yields from a held state, and the state it ends with: it stops reading
  -- at the first `stop`.
  mutual
    drive : S → List A → List Y × S
    drive s []       = [] , s
    drive s (a ∷ as) = after (next s a) as

    after : S × Flow Y → List A → List Y × S
    after (s , go y) as = cons y (drive s as)
    after (s , stop) as = [] , s

    cons : Y → List Y × S → List Y × S
    cons y (ys , s) = (y ∷ ys) , s

  -- `Machine::fold_wrapped` and the yields a `Through` would give: the first item by `first`.
  run′ : List A → Maybe (List Y × S)
  run′ []       = nothing
  run′ (a ∷ as) = just (after (first a) as)

  -- The lifted machine: `Through::next`, which holds `Option<State>`.
  next? : Maybe S → A → Maybe S × Flow Y
  next? nothing  a = just (fst (first a)) , snd (first a)
  next? (just s) a = just (fst (next s a)) , snd (next s a)

  mutual
    drive? : Maybe S → List A → List Y × Maybe S
    drive? m []       = [] , m
    drive? m (a ∷ as) = after? (next? m a) as

    after? : Maybe S × Flow Y → List A → List Y × Maybe S
    after? (m , go y) as = cons? y (drive? m as)
    after? (m , stop) as = [] , m

    cons? : Y → List Y × Maybe S → List Y × Maybe S
    cons? y (ys , m) = (y ∷ ys) , m

  -- What the lifted driver gives, read back: no state is no run.
  some : List Y × S → List Y × Maybe S
  some (ys , s) = ys , just s

  read : Maybe (List Y × S) → List Y × Maybe S
  read nothing  = [] , nothing
  read (just r) = some r

  some-cons : ∀ y r → some (cons y r) ≡ cons? y (some r)
  some-cons y (ys , s) = refl

  mutual
    drive-just : ∀ s as → drive? (just s) as ≡ some (drive s as)
    drive-just s []       = refl
    drive-just s (a ∷ as) = after-just (next s a) as

    after-just : ∀ (r : S × Flow Y) as → after? (just (fst r) , snd r) as ≡ some (after r as)
    after-just (s , go y) as = trans (cong (cons? y) (drive-just s as)) (sym (some-cons y (drive s as)))
    after-just (s , stop) as = refl

  -- `Through` yields what `run` yields and ends in the state `run` ends in, stops included.
  through-is-lifted : ∀ xs → drive? nothing xs ≡ read (run′ xs)
  through-is-lifted []       = refl
  through-is-lifted (a ∷ as) = after-just (first a) as

------------------------------------------------------------------------
-- THE LEVELS MEET.  A summary with `from` is a machine (`Reduce`); the lift of that
-- machine steps as the lifted summary eats.

module Meet {S A : Set} (_∙_ : S → S → S)
            (assoc : ∀ x y z → (x ∙ y) ∙ z ≡ x ∙ (y ∙ z)) (from : A → S) where
  open FreeUnit _∙_ assoc
  open Folds from

  Reduce : Machine A
  Reduce = record { State = S ; first = from ; next = eat }

  lift-commutes : ∀ m a → Started.next (Lift Reduce) m a ≡ eat? m a
  lift-commutes nothing  a = refl
  lift-commutes (just s) a = refl

------------------------------------------------------------------------
-- WHERE THE IDENTIFICATIONS STOP.

-- 1. Lifting is not idempotent: a machine that has a start gains a second "nothing yet".
--    The counit sends both to the start, so `Option<State>` of such a machine has a state
--    too many (`Some(Sum(0))` and `None` are two summaries of nothing).
module NotIdempotent where
  total : Started ℕ
  total = record { State = ℕ ; start = 0 ; next = _+_ }

  open Counit total

  nothing≢just : {A : Set} {x : A} → nothing ≡ just x → ⊥
  nothing≢just ()

  lift-not-idempotent : (ε nothing ≡ ε (just 0)) × (¬ (nothing ≡ just 0))
  lift-not-idempotent = refl , nothing≢just

-- 2. `Head`: the state is the first item.  A start for it, for every item type, would be
--    an element of every type; there is none.  So a `start` required of every machine
--    makes `Head`'s state a `Maybe`.
Head : (A : Set) → Machine A
Head A = record { State = A ; first = λ a → a ; next = λ s _ → s }

no-start-for-head : ((A : Set) → Machine.State (Head A)) → ⊥
no-start-for-head start = start ⊥

-- 3. A seed is not the unit.  `Endo(7)` eating `+1`: from the seed, 8; from the unit of
--    the state's type (zero, for a total), 1.  A fold gated on the state's type starts
--    from the wrong place; the seed is a datum of the machine.
seed-is-not-a-unit : ¬ (feed _+_ 7 (1 ∷ []) ≡ feed _+_ 0 (1 ∷ []))
seed-is-not-a-unit ()

-- 4. A seeded machine is an action at a point, not a homomorphism: its answers do not
--    merge, whatever the merge.  Horner's rule from the seed 1 (a `Mealy(1, |s, x| 2s + x)`):
--    [2] and [0, 0] give the same answer, 4, yet after [0] they give 6 and 8.
--    (`ThirdHom.agda`, `positional-has-no-merge`, in a neighbouring investigation that is not
--    in this repository, is the same bound from
--    the unit.)  So a seeded machine is not a `Reduce<S>` for any merge of its answers.
horner : List ℕ → ℕ
horner = feed (λ s x → 2 * s + x) 1

seeded-no-merge : ¬ (Σ (ℕ → ℕ → ℕ) λ _⊙_ → ∀ xs ys → horner (xs ++ ys) ≡ horner xs ⊙ horner ys)
seeded-no-merge (_⊙_ , hom) =
  absurd (trans (hom (0 ∷ []) (2 ∷ [])) (sym (hom (0 ∷ []) (0 ∷ 0 ∷ []))))
  where
  absurd : 6 ≡ 8 → ⊥
  absurd ()

-- 5. A machine that breaks the law, and what shows it.  The state is a total; the steps
--    add; but the first step counts the first item twice.  `run` and the fold from zero
--    differ on a one-item stream, which is where the law lives (`law-iff-singletons`).
module Broken where
  twice-first : Machine ℕ
  twice-first = record { State = ℕ ; first = λ x → x + x ; next = _+_ }

  open Law twice-first 0

  law-broken-visible : ¬ (run twice-first (1 ∷ []) ≡ just (fold P (1 ∷ [])))
  law-broken-visible ()
