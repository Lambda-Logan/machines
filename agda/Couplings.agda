{-# OPTIONS --without-K --safe #-}

-- THE THREE COUPLINGS BETWEEN CLAUSES that `execution.rs` names, stated and checked.
--
-- 1. `Cutting`: after a stop the arrival places (until_err, take_while, take), the order
--    clause decides the exit clause.
--      cut-in-order        in order, what is left is a prefix of the one arrival: the exit
--                          clause is kept (`Cutting for ConsistentOrder`: E).
--      cut-depends-on-arrival   in no order, two arrivals of one class cut to different
--                          parts, of different lengths: no consumer that needs the whole reads
--                          it, so the whole bit drops (`Parted`).
--      cut-is-a-part       ... and what is left is always a part of the class (a sub-bag):
--                          the law `Prefix` states; a prefix of it is a prefix of the arrival,
--                          so the truncatable bit is kept.
--      cutting-bits        the bits: in order E, in no order (trunc E, no).
-- 2. `Square.absorb`: idempotence × order. Under Idempotent and AnyOrder an earlier copy of
--    what comes later is the same arrival (`repeat-anywhere`); under Idempotent and
--    ConsistentOrder it is not (`repeat-not-anywhere-in-order`). PROVED, both.
-- 3. `Per<AnyOrder, AnyOrder>` ≡ `AnyOrder`. The order clause, one level of `Per`, with
--    `Refused`, transcribed impl by impl from `execution.rs`.
--      per-any-given       as givens they meet the same needs.
--      per-any-need        as needs they are met by the same givens, but for a `Refused`
--                          given (which AnyOrder's blanket impl accepts).
--      per-any-and, per-any-stricter, per-any-rekey, per-any-cutting   the meets, the
--                          rekey readings and `Cutting` agree.
--      per-any-unordered   REFUTED for `AfterRekey::Unordered`: AnyOrder ↦ AnyOrder, but
--                          Per<AnyOrder, AnyOrder> ↦ Refused.
--      per-any-notkeyed    REFUTED for `NotKeyed`: `map` refuses Per<AnyOrder, AnyOrder>.
--      unordered-adjoint-except   with `Refused`, `Unordered`'s Requires is the exact adjoint
--                          of "provides AnyOrder" on every need but Per<AnyOrder, AnyOrder>
--                          (so `Concurrent.NoRequires`, which has no `Refused`, is stale).
--      weaker-refused-not-lower   `FlatOrder::Weaker<Refused, B> = B` treats a Refused given
--                          as the strongest, but `OrderMetBy` has it meet only AnyOrder.

module Couplings where

open import Prelude
open import Lattice using (Given; given; trunc; whole; parted; T; _∧_; _∨_; _⇔_)
import Square as Sq

------------------------------------------------------------------------
-- 1. Cutting.

module Cut {A : Set} (p : A → Bool) where
  takeWhile : List A → List A
  takeWhile []       = []
  takeWhile (x ∷ xs) with p x
  ... | true  = x ∷ takeWhile xs
  ... | false = []

  dropWhile : List A → List A
  dropWhile []       = []
  dropWhile (x ∷ xs) with p x
  ... | true  = dropWhile xs
  ... | false = x ∷ xs

  tw-dw : ∀ xs → takeWhile xs ++ dropWhile xs ≡ xs
  tw-dw []       = refl
  tw-dw (x ∷ xs) with p x
  ... | true  = cong (x ∷_) (tw-dw xs)
  ... | false = refl

  -- In order: the one arrival, cut, is a prefix of it.
  cut-in-order : ∀ xs → Σ (List A) λ rest → takeWhile xs ++ rest ≡ xs
  cut-in-order xs = dropWhile xs , tw-dw xs

  -- In no order: for every arrival ys of the class of xs, the cut is a part of xs.
  cut-is-a-part : ∀ xs ys → ys ↭ xs → Σ (List A) λ rest → (takeWhile ys ++ rest) ↭ xs
  cut-is-a-part xs ys q = dropWhile ys , subst (_↭ xs) (sym (tw-dw ys)) q

  -- A prefix of the cut is a prefix of the arrival: stopping early inside the part is
  -- stopping early in the stream.
  cut-prefix : ∀ ys pre more → pre ++ more ≡ takeWhile ys → Σ (List A) λ rest → pre ++ rest ≡ ys
  cut-prefix ys pre more e =
    (more ++ dropWhile ys) , trans (sym (++-assoc pre more (dropWhile ys)))
                                   (trans (cong (_++ dropWhile ys) e) (tw-dw ys))

-- Two arrivals of one bag, [ok, err] and [err, ok], cut to [ok] and []: a count of the
-- part read to its end is 1 or 0.
cut-depends-on-arrival :
  Σ (List Bool) λ xs → Σ (List Bool) λ ys → (ys ↭ xs)
    × (Cut.takeWhile (λ b → b) xs ≢ Cut.takeWhile (λ b → b) ys)
    × (length (Cut.takeWhile (λ b → b) xs) ≢ length (Cut.takeWhile (λ b → b) ys))
cut-depends-on-arrival =
  (true ∷ false ∷ []) , (false ∷ true ∷ []) , ↭-swap false true ↭-refl , (λ ()) , (λ ())

data Order : Set where in-order no-order : Order

-- `Cutting::Exit<E>`.
cutting : Order → Given → Given
cutting in-order g = g
cutting no-order g = parted g

cutting-bits : ∀ g → (cutting in-order g ≡ g) × (trunc (cutting no-order g) ≡ trunc g) × (whole (cutting no-order g) ≡ false)
cutting-bits g = refl , refl , refl

------------------------------------------------------------------------
-- 2. Idempotence × order (`Square`).

repeat-anywhere : ∀ (xs : List ℕ) {ys} → Sq._⊆_ xs ys → Sq.Same Sq.again Sq.any (xs Sq.++ ys) ys
repeat-anywhere = Sq.absorb

repeat-not-anywhere-in-order :
  Sq.¬ Sq.Same Sq.again Sq.fixed ((1 ∷ 2 ∷ []) Sq.++ (1 ∷ 2 ∷ [])) (1 ∷ 2 ∷ [])
repeat-not-anywhere-in-order = Sq.not-a-band

------------------------------------------------------------------------
-- 3. The order clause, one level of `Per`, with `Refused`.

data Flat : Set where anyF consF : Flat

data Ord : Set where
  anyO consO refO : Ord
  per : Flat → Flat → Ord

flat : Flat → Ord
flat anyF  = anyO
flat consF = consO

-- `Need: OrderMetBy<Given>` on flat clauses.
metF : Flat → Flat → Bool
metF anyF  _     = true
metF consF consF = true
metF consF anyF  = false

-- `Need: OrderMetBy<Given>`, impl by impl.
met : Ord → Ord → Bool
met anyO      _           = true                          -- impl<G> OrderMetBy<G> for AnyOrder
met consO     consO       = true                          -- met!(ConsistentOrder <= ConsistentOrder)
met consO     (per k v)   = metF consF k ∧ metF consF v   -- impl OrderMetBy<Per<K, V>> for ConsistentOrder
met consO     anyO        = false
met consO     refO        = false
met refO      _           = false                         -- no impl has Refused as the need
met (per k v) consO       = true                          -- impl OrderMetBy<ConsistentOrder> for Per<K, V>
met (per k v) (per k′ v′) = metF k k′ ∧ metF v v′          -- impl OrderMetBy<Per<K2, V2>> for Per<K, V>
met (per k v) anyO        = metF k anyF ∧ metF v anyF     -- impl OrderMetBy<AnyOrder> for Per<K, V>
met (per k v) refO        = false

-- `And` (the weaker of givens); `Refused` has no `And` impl, given as itself.
andF : Flat → Flat → Flat
andF consF consF = consF
andF _     _     = anyF

andO : Ord → Ord → Ord
andO anyO      anyO        = anyO
andO anyO      consO       = anyO
andO consO     anyO        = anyO
andO consO     consO       = consO
andO anyO      (per _ _)   = anyO
andO (per _ _) anyO        = anyO
andO consO     (per k v)   = per k v
andO (per k v) consO       = per k v
andO (per k v) (per k′ v′) = per (andF k k′) (andF v v′)
andO _         _           = refO

-- `Stricter` (the meet of needs).
strF : Flat → Flat → Flat
strF anyF  b = b
strF consF _ = consF

strO : Ord → Ord → Ord
strO refO      _           = refO
strO _         refO        = refO
strO anyO      b           = b
strO consO     anyO        = consO
strO consO     consO       = consO
strO consO     (per _ _)   = consO
strO (per k v) anyO        = per k v
strO (per _ _) consO       = consO
strO (per k v) (per k′ v′) = per (strF k k′) (strF v v′)

-- `AfterRekey`, its six readings, for flat V.
record Rekey : Set where
  constructor rk
  field out before says revalued unrevalued unordered : Ord
open Rekey

rekey : Ord → Rekey
rekey anyO          = rk anyO anyO anyO anyO anyO anyO
rekey consO         = rk consO consO consO consO consO refO
rekey refO          = rk refO refO refO refO refO refO
rekey (per consF v) = rk (flat v) consO consO (per consF v) (per consF v) refO
rekey (per anyF v)  = rk anyO (flat v) (flat v) (per anyF v) (per anyF v) refO

-- `Cutting`: in order, or in no order; `Refused` has none.
data Cutting : Set where keeps parts none : Cutting
cuttingO : Ord → Cutting
cuttingO consO         = keeps
cuttingO anyO          = parts
cuttingO (per consF _) = keeps
cuttingO (per anyF _)  = parts
cuttingO refO          = none

-- `NotKeyed`.
notKeyed : Ord → Bool
notKeyed anyO  = true
notKeyed consO = true
notKeyed _     = false

-- Sameness as a given, and as a need on the givens a stream can have (not `Refused`).
SameGiven : Ord → Ord → Set
SameGiven g₁ g₂ = ∀ n → met n g₁ ≡ met n g₂

data Real : Ord → Set where
  r-any  : Real anyO
  r-cons : Real consO
  r-per  : ∀ k v → Real (per k v)

SameNeed : Ord → Ord → Set
SameNeed n₁ n₂ = ∀ g → Real g → met n₁ g ≡ met n₂ g

PA : Ord
PA = per anyF anyF

per-any-given : SameGiven PA anyO
per-any-given anyO            = refl
per-any-given consO           = refl
per-any-given refO            = refl
per-any-given (per anyF anyF)   = refl
per-any-given (per anyF consF)  = refl
per-any-given (per consF anyF)  = refl
per-any-given (per consF consF) = refl

per-any-need : SameNeed PA anyO
per-any-need anyO      r-any       = refl
per-any-need consO     r-cons      = refl
per-any-need (per k v) (r-per k v) = refl

-- ... and the one given where they part: a `Refused` order.
per-any-need-refused : (met anyO refO ≡ true) × (met PA refO ≡ false)
per-any-need-refused = refl , refl

per-any-and : ∀ g → Real g → SameGiven (andO PA g) (andO anyO g)
per-any-and anyO          r-any       = λ _ → refl
per-any-and consO         r-cons      = per-any-given
per-any-and (per k v)     (r-per k v) = per-any-given

per-any-stricter : ∀ n → SameNeed (strO PA n) (strO anyO n)
per-any-stricter anyO            = per-any-need
per-any-stricter consO           = λ _ _ → refl
per-any-stricter refO            = λ _ _ → refl
per-any-stricter (per anyF anyF)   = λ _ _ → refl
per-any-stricter (per anyF consF)  = λ _ _ → refl
per-any-stricter (per consF anyF)  = λ _ _ → refl
per-any-stricter (per consF consF) = λ _ _ → refl

per-any-rekey : (out (rekey PA) ≡ out (rekey anyO)) × (before (rekey PA) ≡ before (rekey anyO))
              × (says (rekey PA) ≡ says (rekey anyO))
              × SameGiven (revalued (rekey PA)) (revalued (rekey anyO))
              × SameNeed (unrevalued (rekey PA)) (unrevalued (rekey anyO))
per-any-rekey = refl , refl , refl , per-any-given , per-any-need

per-any-cutting : cuttingO PA ≡ cuttingO anyO
per-any-cutting = refl

-- REFUTED: the reading before a machine that forgets the order.
per-any-unordered : (unordered (rekey anyO) ≡ anyO) × (unordered (rekey PA) ≡ refO)
                  × ¬ SameNeed (unordered (rekey PA)) (unordered (rekey anyO))
per-any-unordered = refl , refl , (λ s → differ (s consO r-cons))
  where
  differ : false ≡ true → ⊥
  differ ()

-- REFUTED: `map` keeps AnyOrder and refuses Per<AnyOrder, AnyOrder>.
per-any-notkeyed : (notKeyed anyO ≡ true) × (notKeyed PA ≡ false)
per-any-notkeyed = refl , refl

-- `Unordered::Requires`'s order is `AfterRekey::Unordered`; its `Provides` is AnyOrder. The
-- adjunction "Requires N met by G ⇔ N met by AnyOrder" holds for every real given and every
-- need but Per<AnyOrder, AnyOrder>.
unordered-adjoint-except : ∀ n g → Real g → n ≢ PA → met (unordered (rekey n)) g ≡ met n anyO
unordered-adjoint-except anyO              g _ _ = refl
unordered-adjoint-except consO             anyO      r-any       _ = refl
unordered-adjoint-except consO             consO     r-cons      _ = refl
unordered-adjoint-except consO             (per k v) (r-per k v) _ = refl
unordered-adjoint-except refO              g _ _ = refl
unordered-adjoint-except (per anyF anyF)   g _ ne = ⊥-elim (ne refl)
  where
  ⊥-elim : {B : Set} → ⊥ → B
  ⊥-elim ()
unordered-adjoint-except (per anyF consF)  g _ _ = refl
unordered-adjoint-except (per consF anyF)  g _ _ = refl
unordered-adjoint-except (per consF consF) g _ _ = refl

unordered-not-adjoint-at-PA : (met (unordered (rekey PA)) consO ≡ false) × (met PA anyO ≡ true)
unordered-not-adjoint-at-PA = refl , refl

-- `FlatOrder::Weaker` on flat orders; `Refused` is its unit.
weakerFlat : Ord → Ord → Ord
weakerFlat refO  b = b
weakerFlat consO b = b
weakerFlat anyO  _ = anyO
weakerFlat b     _ = b

-- The weaker of a Refused given and ConsistentOrder meets a need Refused does not.
weaker-refused-not-lower : (met consO (weakerFlat refO consO) ≡ true) × (met consO refO ≡ false)
weaker-refused-not-lower = refl , refl
