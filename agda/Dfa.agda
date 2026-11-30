{-# OPTIONS --without-K --safe #-}

-- `machines::DfaMachine`: a finite machine, its step tabulated. Three laws of v3.
--
--   L2 classes are the kernel
--     classes-are-positions   the Rust fold (an input joins the first class whose column
--                             equals its own, or opens one) gives each input the position
--                             of its column in the final list of representatives
--     kernel                  two columns of the inputs have the same position iff equal
--     columns                 two columns are equal iff every listed state steps alike
--   L7 Mealy trace composes
--     trace-++                with no `Break` in `xs`, the yields over `xs ++ ys` are those
--                             over `xs`, then those over `ys` from the state after `xs`
--   L9 eating a run (`StartAt<DfaMachine>: MutatedBy<Seq>`)
--     walk-ok, walk-refuses   the run is eaten as its items (`feed`) iff no cell breaks;
--                             else it is refused, the state untouched (`TryFeed`'s law)

module Dfa where

open import Prelude
open import Action using (feed; feed-++)

data Dec (P : Set) : Set where
  yes : P → Dec P
  no  : ¬ P → Dec P

-- Membership up to the decidable equality the Rust `==` is.
infix 4 _∈_
data _∈_ {A : Set} (x : A) : List A → Set where
  here  : ∀ {y ys} → y ≡ x → x ∈ (y ∷ ys)
  there : ∀ {y ys} → x ∈ ys → x ∈ (y ∷ ys)

suc-inj : ∀ {m n} → suc m ≡ suc n → m ≡ n
suc-inj refl = refl

zero≢suc : ∀ {n} → zero ≢ suc n
zero≢suc ()

⊥-elim : {A : Set} → ⊥ → A
⊥-elim ()

------------------------------------------------------------------------
-- L2. Columns are values of a type with decidable equality (the Rust cells are compared
-- with `PartialEq`); the classing is the Rust fold over the inputs' columns.

module Kernel {A : Set} (_≟_ : (x y : A) → Dec (x ≡ y)) where

  -- `Iterator::position(|r| *r == x)`: the first index of `x`, or the length if absent.
  pos : List A → A → ℕ
  pos []       x = 0
  pos (r ∷ rs) x with r ≟ x
  ... | yes _ = 0
  ... | no  _ = suc (pos rs x)

  member? : (x : A) (xs : List A) → Dec (x ∈ xs)
  member? x []       = no λ ()
  member? x (r ∷ rs) with r ≟ x | member? x rs
  ... | yes p | _     = yes (here p)
  ... | no  p | yes q = yes (there q)
  ... | no  p | no  q = no λ { (here e) → p e ; (there m) → q m }

  -- One input's column: kept if a class has it, else a new class at the end.
  add : List A → A → List A
  add rs c with member? c rs
  ... | yes _ = rs
  ... | no  _ = rs ++ (c ∷ [])

  -- The Rust fold: the class each input got when it was read, and the representatives.
  classes : List A → List A → List ℕ
  classes rs []       = []
  classes rs (c ∷ cs) = pos (add rs c) c ∷ classes (add rs c) cs

  reps : List A → List A → List A
  reps rs cs = feed add rs cs

  map : {B C : Set} → (B → C) → List B → List C
  map f []       = []
  map f (x ∷ xs) = f x ∷ map f xs

  ∈-++ˡ : ∀ {x : A} (xs ys : List A) → x ∈ xs → x ∈ (xs ++ ys)
  ∈-++ˡ (y ∷ xs) ys (here e)  = here e
  ∈-++ˡ (y ∷ xs) ys (there m) = there (∈-++ˡ xs ys m)

  ∈-++ʳ : ∀ {x : A} (xs ys : List A) → x ∈ ys → x ∈ (xs ++ ys)
  ∈-++ʳ []       ys m = m
  ∈-++ʳ (y ∷ xs) ys m = there (∈-++ʳ xs ys m)

  add-∈ : ∀ rs c → c ∈ add rs c
  add-∈ rs c with member? c rs
  ... | yes m = m
  ... | no  _ = ∈-++ʳ rs (c ∷ []) (here refl)

  -- The representatives only grow at the end.
  add-grows : ∀ rs c → Σ (List A) λ e → add rs c ≡ rs ++ e
  add-grows rs c with member? c rs
  ... | yes _ = [] , sym (++-[] rs)
  ... | no  _ = c ∷ [] , refl

  reps-grow : ∀ rs cs → Σ (List A) λ e → reps rs cs ≡ rs ++ e
  reps-grow rs []       = [] , sym (++-[] rs)
  reps-grow rs (c ∷ cs) with add-grows rs c | reps-grow (add rs c) cs
  ... | e , p | e′ , q = e ++ e′ , trans q (trans (cong (_++ e′) p) (++-assoc rs e e′))

  -- A position found in a prefix stays: appending moves no first occurrence.
  pos-++ : ∀ {x} xs ys → x ∈ xs → pos (xs ++ ys) x ≡ pos xs x
  pos-++ {x} (r ∷ rs) ys m with r ≟ x
  ... | yes _ = refl
  pos-++ {x} (r ∷ rs) ys (here e)  | no ¬e = ⊥-elim (¬e e)
  pos-++ {x} (r ∷ rs) ys (there m) | no _ = cong suc (pos-++ rs ys m)

  -- Every input's class is the position of its column in the final representatives.
  classes-are-positions : ∀ rs cs → classes rs cs ≡ map (pos (reps rs cs)) cs
  classes-are-positions rs []       = refl
  classes-are-positions rs (c ∷ cs) with reps-grow (add rs c) cs
  ... | e , p =
    cong₂ _∷_ (sym (trans (cong (λ r → pos r c) p) (pos-++ (add rs c) e (add-∈ rs c))))
              (classes-are-positions (add rs c) cs)

  -- Every input's column is among the final representatives.
  reps-has : ∀ rs cs {c} → c ∈ cs → c ∈ reps rs cs
  reps-has rs (d ∷ cs) {c} (here refl) with reps-grow (add rs c) cs
  ... | e , p = subst (λ r → c ∈ r) (sym p) (∈-++ˡ (add rs c) e (add-∈ rs c))
  reps-has rs (d ∷ cs) (there m) = reps-has (add rs d) cs m

  -- The position of a present value names it.
  pos-injective : ∀ {x y} xs → x ∈ xs → y ∈ xs → pos xs x ≡ pos xs y → x ≡ y
  pos-injective {x} {y} (r ∷ rs) mx my e with r ≟ x | r ≟ y
  ... | yes p | yes q = trans (sym p) q
  ... | yes p | no  q = ⊥-elim (zero≢suc e)
  ... | no  p | yes q = ⊥-elim (zero≢suc (sym e))
  pos-injective (r ∷ rs) (here ex) my e | no p | no q = ⊥-elim (p ex)
  pos-injective (r ∷ rs) (there mx) (here ey) e | no p | no q = ⊥-elim (q ey)
  pos-injective (r ∷ rs) (there mx) (there my) e | no p | no q =
    pos-injective rs mx my (suc-inj e)

  -- L2: two inputs' classes agree iff their columns do (from `classes-are-positions`, the
  -- class is `pos (reps [] cs)` of the column).
  kernel : ∀ cs {c d} → c ∈ cs → d ∈ cs
         → (pos (reps [] cs) c ≡ pos (reps [] cs) d → c ≡ d)
         × (c ≡ d → pos (reps [] cs) c ≡ pos (reps [] cs) d)
  kernel cs mc md =
    (λ e → pos-injective (reps [] cs) (reps-has [] cs mc) (reps-has [] cs md) e)
    , cong (pos (reps [] cs))

-- A column is the input's cells from every listed state: equal columns are equal cells.
module Columns {S I C : Set} (step : S → I → C) where

  column : List S → I → List C
  column []       i = []
  column (s ∷ ss) i = step s i ∷ column ss i

  ∷-inj : {X : Set} {x y : X} {xs ys : List X} → (x ∷ xs) ≡ (y ∷ ys) → (x ≡ y) × (xs ≡ ys)
  ∷-inj refl = refl , refl

  columns : ∀ ss i j
          → (column ss i ≡ column ss j → ∀ s → s ∈ ss → step s i ≡ step s j)
          × ((∀ s → s ∈ ss → step s i ≡ step s j) → column ss i ≡ column ss j)
  columns []       i j = (λ _ s ()) , (λ _ → refl)
  columns (t ∷ ss) i j =
    (λ e s m → go e s m) , (λ f → cong₂ _∷_ (f t (here refl)) (snd (columns ss i j) (λ s m → f s (there m))))
    where
    go : column (t ∷ ss) i ≡ column (t ∷ ss) j → ∀ s → s ∈ (t ∷ ss) → step s i ≡ step s j
    go e s (here refl) = fst (∷-inj e)
    go e s (there m)   = fst (columns ss i j) (snd (∷-inj e)) s m

------------------------------------------------------------------------
-- L7 and L9. A cell is a state and a flow; `nothing` is `Break(())`.

module Mealy {S I Y : Set} (step : S → I → S × Maybe Y) where

  -- The state part: the action of the words (`Action.feed`).
  next : S → I → S
  next s i = fst (step s i)

  mutual
    -- The yields of a run from `s`, up to and not past the first `Break`.
    trace : S → List I → List Y
    trace s []       = []
    trace s (i ∷ is) = trace′ (step s i) is

    trace′ : S × Maybe Y → List I → List Y
    trace′ (t , just y)  is = y ∷ trace t is
    trace′ (t , nothing) is = []

  mutual
    -- No cell breaks on the way through `xs` from `s`.
    NoBreak : S → List I → Set
    NoBreak s []       = ⊤
    NoBreak s (i ∷ is) = NoBreak′ (step s i) is

    NoBreak′ : S × Maybe Y → List I → Set
    NoBreak′ (t , just _)  is = NoBreak t is
    NoBreak′ (t , nothing) is = ⊥

  mutual
    -- L7: the trace composes past a prefix with no break.
    trace-++ : ∀ s xs ys → NoBreak s xs
             → trace s (xs ++ ys) ≡ trace s xs ++ trace (feed next s xs) ys
    trace-++ s []       ys _  = refl
    trace-++ s (i ∷ is) ys nb = trace′-++ (step s i) is ys nb

    trace′-++ : ∀ c is ys → NoBreak′ c is
              → trace′ c (is ++ ys) ≡ trace′ c is ++ trace (feed next (fst c) is) ys
    trace′-++ (t , just y)  is ys nb = cong (y ∷_) (trace-++ t is ys nb)
    trace′-++ (t , nothing) is ys ()

  mutual
    -- L9: `walk`, the run loop on the jump table: the state after the run, or a refusal.
    walk : S → List I → Maybe S
    walk s []       = just s
    walk s (i ∷ is) = walk′ (step s i) is

    walk′ : S × Maybe Y → List I → Maybe S
    walk′ (t , just _)  is = walk t is
    walk′ (t , nothing) is = nothing

  mutual
    -- A run with no break is eaten as its items, in order.
    walk-ok : ∀ s xs → NoBreak s xs → walk s xs ≡ just (feed next s xs)
    walk-ok s []       _  = refl
    walk-ok s (i ∷ is) nb = walk′-ok (step s i) is nb

    walk′-ok : ∀ c is → NoBreak′ c is → walk′ c is ≡ just (feed next (fst c) is)
    walk′-ok (t , just _)  is nb = walk-ok t is nb
    walk′-ok (t , nothing) is ()

  mutual
    -- A run with a break is refused: the caller keeps the state it had (`TryFeed`'s law).
    walk-refuses : ∀ s xs → ¬ NoBreak s xs → walk s xs ≡ nothing
    walk-refuses s []       nb = ⊥-elim (nb tt)
    walk-refuses s (i ∷ is) nb = walk′-refuses (step s i) is nb

    walk′-refuses : ∀ c is → ¬ NoBreak′ c is → walk′ c is ≡ nothing
    walk′-refuses (t , just _)  is nb = walk-refuses t is nb
    walk′-refuses (t , nothing) is nb = refl

  -- Runs eaten in turn are the whole eaten at once: `feed-++` on the state part.
  walk-++ : ∀ s xs ys → NoBreak s xs → NoBreak (feed next s xs) ys
          → walk s (xs ++ ys) ≡ just (feed next (feed next s xs) ys)
  walk-++ s xs ys nx ny = trans (walk-ok s (xs ++ ys) (nobreak-++ s xs ys nx ny))
                                (cong just (feed-++ next s xs ys))
    where
    mutual
      nobreak-++ : ∀ s xs ys → NoBreak s xs → NoBreak (feed next s xs) ys → NoBreak s (xs ++ ys)
      nobreak-++ s []       ys _  ny = ny
      nobreak-++ s (i ∷ is) ys nx ny = nobreak′-++ (step s i) is ys nx ny

      nobreak′-++ : ∀ c is ys → NoBreak′ c is → NoBreak (feed next (fst c) is) ys
                  → NoBreak′ c (is ++ ys)
      nobreak′-++ (t , just _)  is ys nx ny = nobreak-++ t is ys nx ny
      nobreak′-++ (t , nothing) is ys () ny
