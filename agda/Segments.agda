{-# OPTIONS --without-K --safe #-}

-- IS A PER-SEGMENT CHECK SOUND? A state is fed segment A and later segment B. Each
-- segment separately met what the state needs. Does the whole history?
--
-- The lemma (`segmentwise`, `segments-within-whole`): a need is a set of arrivals the state
-- cannot tell apart, a relation R on lists. If the state cannot tell R-related arrivals
-- apart FROM EVERY STATE, then it cannot tell apart two histories whose segments are
-- R-related one by one. And if R is kept by ++ (a congruence), such histories are
-- R-related as wholes: nothing was lost by checking segment by segment.
--
-- The three relations of the crate's needs are kept by ++:
--   reordering (`↭-++`), a retry in place (`⇝-++`), and "the same within each key"
--   (`key-++`).
--
-- What the lemma does NOT give, clause by clause, each with its counterexample:
--   idempotence  `once-not-closed`        every segment has each item once; the history does not
--                `boundary-retry`         ... and when the repeat is the last item, it is in place
--                `last-sees-replayed-block`  ... but a replayed block is a change of order
--   consistency  `segment-order-observable` each segment in a fixed order; their order among
--                                         themselves is not; the last item differs
--                `batches-commute`        a state whose steps commute takes batches in any order
--   finiteness   `always-more`            infinitely many segments: no read is of the whole
--   exit policy  `read-is-prefix`         a read between segments is the fold of the prefix
--                `read-sees-segmentation` ... and it sees where the segments were cut, even
--                                         when the final answer does not
--   the law      `unit-orbit-not-enough`  a law stated only from the unit says nothing of a
--                                         state that the unit never reaches

module Segments where

open import Prelude
open import Action using (feed; feeds; feed-++; feed-segments)

------------------------------------------------------------------------
-- The lemma.

-- Two histories, segment by segment.
data Each {A : Set} (R : List A → List A → Set) : List (List A) → List (List A) → Set where
  []  : Each R [] []
  _∷_ : ∀ {xs ys xss yss} → R xs ys → Each R xss yss → Each R (xs ∷ xss) (ys ∷ yss)

module Lemma {S A : Set} (step : S → A → S) (R : List A → List A → Set) where

  -- The state cannot tell R-related arrivals apart, whatever state it is in.
  Blind : Set
  Blind = ∀ s {xs ys} → R xs ys → feed step s xs ≡ feed step s ys

  -- SOUNDNESS of the per-segment check.
  segmentwise : Blind → ∀ s {xss yss} → Each R xss yss → feeds step s xss ≡ feeds step s yss
  segmentwise blind s []                      = refl
  segmentwise blind s (_∷_ {xs} {ys} {xss} {yss} r rs) =
    trans (cong (λ t → feeds step t xss) (blind s r)) (segmentwise blind (feed step s ys) rs)

  -- R is kept by ++.
  Congruence : Set
  Congruence = ∀ {xs xs′ ys ys′} → R xs xs′ → R ys ys′ → R (xs ++ ys) (xs′ ++ ys′)

  -- Nothing is lost: histories related segment by segment are related as wholes.
  segments-within-whole : Congruence → R [] [] → ∀ {xss yss} → Each R xss yss → R (concat xss) (concat yss)
  segments-within-whole cong[] r[] []       = r[]
  segments-within-whole cong[] r[] (r ∷ rs) = cong[] r (segments-within-whole cong[] r[] rs)

  -- The same statement read on whole histories (the `Chained` reading): a state blind to R
  -- on one stream is blind to it on the chain of the segments.
  chained : Blind → Congruence → R [] [] → ∀ s {xss yss} → Each R xss yss
          → feed step s (concat xss) ≡ feed step s (concat yss)
  chained blind cong[] r[] s rs = blind s (segments-within-whole cong[] r[] rs)

------------------------------------------------------------------------
-- The crate's three relations are kept by ++.

↭-++ˡ : {A : Set} (zs : List A) {xs ys : List A} → xs ↭ ys → zs ++ xs ↭ zs ++ ys
↭-++ˡ []       p = p
↭-++ˡ (z ∷ zs) p = ↭-prep z (↭-++ˡ zs p)

↭-++ʳ : {A : Set} {xs ys : List A} (zs : List A) → xs ↭ ys → xs ++ zs ↭ ys ++ zs
↭-++ʳ zs ↭-refl          = ↭-refl
↭-++ʳ zs (↭-prep x p)    = ↭-prep x (↭-++ʳ zs p)
↭-++ʳ zs (↭-swap x y p)  = ↭-swap x y (↭-++ʳ zs p)
↭-++ʳ zs (↭-trans p q)   = ↭-trans (↭-++ʳ zs p) (↭-++ʳ zs q)

↭-++ : {A : Set} {xs xs′ ys ys′ : List A} → xs ↭ xs′ → ys ↭ ys′ → xs ++ ys ↭ xs′ ++ ys′
↭-++ {xs′ = xs′} {ys = ys} p q = ↭-trans (↭-++ʳ ys p) (↭-++ˡ xs′ q)

⇝-++ˡ : {A : Set} (zs : List A) {xs ys : List A} → xs ⇝ ys → zs ++ xs ⇝ zs ++ ys
⇝-++ˡ []       p = p
⇝-++ˡ (z ∷ zs) p = ⇝-prep z (⇝-++ˡ zs p)

⇝-++ʳ : {A : Set} {xs ys : List A} (zs : List A) → xs ⇝ ys → xs ++ zs ⇝ ys ++ zs
⇝-++ʳ zs ⇝-refl          = ⇝-refl
⇝-++ʳ zs (⇝-prep x p)    = ⇝-prep x (⇝-++ʳ zs p)
⇝-++ʳ zs (⇝-again x p)   = ⇝-again x (⇝-++ʳ zs p)
⇝-++ʳ zs (⇝-trans p q)   = ⇝-trans (⇝-++ʳ zs p) (⇝-++ʳ zs q)

⇝-++ : {A : Set} {xs xs′ ys ys′ : List A} → xs ⇝ xs′ → ys ⇝ ys′ → xs ++ ys ⇝ xs′ ++ ys′
⇝-++ {xs′ = xs′} {ys = ys} p q = ⇝-trans (⇝-++ʳ ys p) (⇝-++ˡ xs′ q)

-- `Per<AnyOrder, ConsistentOrder>`: two arrivals of pairs are the same when, for every
-- key, the values of that key come in the same order.
module Keyed {K V : Set} (same : K → K → Bool) where

  of-key : K → List (K × V) → List V
  of-key k []             = []
  of-key k ((k′ , v) ∷ xs) with same k k′
  ... | true  = v ∷ of-key k xs
  ... | false = of-key k xs

  SameWithinKeys : List (K × V) → List (K × V) → Set
  SameWithinKeys xs ys = ∀ k → of-key k xs ≡ of-key k ys

  of-key-++ : (k : K) (xs ys : List (K × V)) → of-key k (xs ++ ys) ≡ of-key k xs ++ of-key k ys
  of-key-++ k []              ys = refl
  of-key-++ k ((k′ , v) ∷ xs) ys with same k k′
  ... | true  = cong (v ∷_) (of-key-++ k xs ys)
  ... | false = of-key-++ k xs ys

  key-++ : ∀ {xs xs′ ys ys′} → SameWithinKeys xs xs′ → SameWithinKeys ys ys′
         → SameWithinKeys (xs ++ ys) (xs′ ++ ys′)
  key-++ {xs} {xs′} {ys} {ys′} p q k =
    trans (of-key-++ k xs ys) (trans (cong₂ _++_ (p k) (q k)) (sym (of-key-++ k xs′ ys′)))

------------------------------------------------------------------------
-- Where a state's blindness comes from: laws of its step, AT EVERY STATE.

module Laws {S A : Set} (step : S → A → S) where

  -- Steps commute: the state is blind to reordering (`MutatedBy`'s first law).
  Commutes : Set
  Commutes = ∀ s x y → step (step s x) y ≡ step (step s y) x

  blind-to-order : Commutes → ∀ s {xs ys} → xs ↭ ys → feed step s xs ≡ feed step s ys
  blind-to-order c s ↭-refl                    = refl
  blind-to-order c s (↭-prep x p)              = blind-to-order c (step s x) p
  blind-to-order c s (↭-swap x y {xs} {ys} p)  =
    trans (blind-to-order c (step (step s x) y) p) (cong (λ t → feed step t ys) (c s x y))
  blind-to-order c s (↭-trans p q)             = trans (blind-to-order c s p) (blind-to-order c s q)

  -- Eating an item again right away changes nothing: blind to a retry in place
  -- (`MutatedBy`'s second law).
  Idempotent : Set
  Idempotent = ∀ s x → step (step s x) x ≡ step s x

  blind-to-retry : Idempotent → ∀ s {xs ys} → xs ⇝ ys → feed step s xs ≡ feed step s ys
  blind-to-retry i s ⇝-refl                 = refl
  blind-to-retry i s (⇝-prep x p)           = blind-to-retry i (step s x) p
  blind-to-retry i s (⇝-again x {xs} {ys} p) =
    trans (blind-to-retry i (step s x) p) (cong (λ t → feed step t ys) (sym (i s x)))
  blind-to-retry i s (⇝-trans p q)          = trans (blind-to-retry i s p) (blind-to-retry i s q)

------------------------------------------------------------------------
-- The lemma at the crate's needs: a state that takes any order takes segments each in any
-- order; a state that takes retries takes segments each with retries in place.

module AtNeeds {S A : Set} (step : S → A → S) where
  open Laws step
  open Lemma step

  any-order-segmentwise : Commutes → ∀ s {xss yss} → Each _↭_ xss yss → feeds step s xss ≡ feeds step s yss
  any-order-segmentwise c = segmentwise _↭_ (blind-to-order c)

  retries-segmentwise : Idempotent → ∀ s {xss yss} → Each _⇝_ xss yss → feeds step s xss ≡ feeds step s yss
  retries-segmentwise i = segmentwise _⇝_ (blind-to-retry i)

  -- CONSISTENCY, the lawful half: for a state whose steps commute, the segments themselves
  -- may arrive in any order (batches from a channel).
  ++-comm : (xs ys : List A) → xs ++ ys ↭ ys ++ xs
  ++-comm []       ys = subst (ys ↭_) (sym (++-[] ys)) ↭-refl
  ++-comm (x ∷ xs) ys = ↭-trans (↭-prep x (++-comm xs ys)) (shift x ys xs)
    where
    shift : ∀ x (ys zs : List A) → x ∷ (ys ++ zs) ↭ ys ++ (x ∷ zs)
    shift x []       zs = ↭-refl
    shift x (y ∷ ys) zs = ↭-trans (↭-swap x y ↭-refl) (↭-prep y (shift x ys zs))

  batches-commute : Commutes → ∀ s xs ys → feed step (feed step s xs) ys ≡ feed step (feed step s ys) xs
  batches-commute c s xs ys =
    trans (sym (feed-++ step s xs ys))
          (trans (blind-to-order c s (++-comm xs ys)) (feed-++ step s ys xs))

  -- UNIQUENESS, the lawful half: the last item of one segment delivered again as the
  -- first of the next (resuming after a failure, at least once) is a retry IN PLACE in
  -- the state's history, whatever the segments say.
  boundary-retry : Idempotent → ∀ s xs x ys
                 → feed step (feed step s (xs ++ (x ∷ []))) (x ∷ ys) ≡ feed step (feed step s (xs ++ (x ∷ []))) ys
  boundary-retry i s xs x ys =
    cong (λ t → feed step t ys)
         (trans (cong (λ t → step t x) (feed-++ step s xs (x ∷ [])))
                (trans (i (feed step s xs) x) (sym (feed-++ step s xs (x ∷ [])))))

------------------------------------------------------------------------
-- The counterexamples. Items are numbers; in `once-not-closed` a number names an item
-- (which 7 it is), so that "the same 7 again" can be said.

-- The last item (`fold::Last`): needs a consistent order; blind to a retry in place.
last : ℕ → ℕ → ℕ
last _ x = x

-- The count (`fold::Count`): needs no retries; blind to order.
count : ℕ → ℕ → ℕ
count n _ = suc n

-- The total (`fold::Sum`): needs no retries; blind to order.
total : ℕ → ℕ → ℕ
total n x = n + x

-- UNIQUENESS. "Every occurrence is a distinct item" is a fact about the items, not a
-- relation between arrivals, and it is not kept by ++: two segments that each deliver
-- item 7 once. Each lists its items once; the history has the same 7 twice.
data _∈_ {A : Set} (x : A) : List A → Set where
  here  : ∀ {xs} → x ∈ (x ∷ xs)
  there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)

data Once {A : Set} : List A → Set where
  []  : Once []
  _∷_ : ∀ {x xs} → ¬ (x ∈ xs) → Once xs → Once (x ∷ xs)

once-not-closed : Once (7 ∷ []) × Once (7 ∷ []) × ¬ Once ((7 ∷ []) ++ (7 ∷ []))
once-not-closed = ((λ ()) ∷ []) , ((λ ()) ∷ []) , λ { (not-in ∷ _) → not-in here }

-- ... and a count sees it: one 7, counted twice.
count-sees-boundary-repeat : feed count (feed count 0 (7 ∷ [])) (7 ∷ []) ≢ feed count 0 (7 ∷ [])
count-sees-boundary-repeat ()

-- What does keep it: segments that share no item.
∈-++ : {A : Set} {x : A} (xs : List A) {ys : List A} → x ∈ (xs ++ ys) → (x ∈ xs) ⊎ (x ∈ ys)
∈-++ []       p         = inr p
∈-++ (x ∷ xs) here      = inl here
∈-++ (y ∷ xs) (there p) with ∈-++ xs p
... | inl q = inl (there q)
... | inr q = inr q

once-of-disjoint : {A : Set} {xs ys : List A} → Once xs → Once ys
                 → (∀ {x} → x ∈ xs → ¬ (x ∈ ys)) → Once (xs ++ ys)
once-of-disjoint []                  oy apart = oy
once-of-disjoint (_∷_ {x} {xs} n ox) oy apart = not-in ∷ once-of-disjoint ox oy (λ p → apart (there p))
  where
  not-in : ¬ (x ∈ (xs ++ _))
  not-in p with ∈-++ xs p
  ... | inl q = n q
  ... | inr q = apart here q

-- A replayed BLOCK is not a retry in place: the batch 1, 2 delivered, then 1 again. The
-- last item changes, though `last` is blind to every retry in place.
last-idempotent : Laws.Idempotent last
last-idempotent s x = refl

last-sees-replayed-block : feed last (feed last 0 (1 ∷ 2 ∷ [])) (1 ∷ []) ≢ feed last 0 (1 ∷ 2 ∷ [])
last-sees-replayed-block ()

-- CONSISTENCY. Each segment is in one fixed order (it has one item). Which segment is fed
-- first is not fixed. Every per-segment check passes, and the answer differs.
segment-order-observable : feed last (feed last 0 (1 ∷ [])) (2 ∷ []) ≢ feed last (feed last 0 (2 ∷ [])) (1 ∷ [])
segment-order-observable ()

-- FINITENESS. Infinitely many segments, each of which ends and has an item: after every
-- read there is more, so no read is a read of the whole history.
_<_ : ℕ → ℕ → Set
m < n = Σ ℕ (λ k → suc (m + k) ≡ n)

length-++ : {A : Set} (xs ys : List A) → length (xs ++ ys) ≡ length xs + length ys
length-++ []       ys = refl
length-++ (x ∷ xs) ys = cong suc (length-++ xs ys)

module Forever {A : Set} (segment : ℕ → List A) (has-item : ∀ n → Σ A (λ x → Σ (List A) (λ xs → segment n ≡ x ∷ xs))) where

  -- The history after the first `n` segments.
  history : ℕ → List A
  history zero    = []
  history (suc n) = history n ++ segment n

  +-suc : ∀ m n → m + suc n ≡ suc (m + n)
  +-suc zero    n = refl
  +-suc (suc m) n = cong suc (+-suc m n)

  always-more : ∀ n → length (history n) < length (history (suc n))
  always-more n with has-item n
  ... | x , xs , eq =
    length xs ,
    sym (trans (length-++ (history n) (segment n))
               (trans (cong (λ t → length (history n) + length t) eq) (+-suc (length (history n)) (length xs))))

-- EXIT POLICY. A read between segments is the fold of the items so far: true of the
-- prefix, by the action law, and of nothing else.
read-is-prefix : {S A : Set} (step : S → A → S) (s : S) (xs ys : List A)
               → feed step s (xs ++ ys) ≡ feed step (feed step s xs) ys
read-is-prefix = feed-++

-- It is the whole's answer only for a fold that is exact on a prefix (`ExitPolicy.agda`:
-- `first-prefix-exact`); for the last item it is wrong (`last-prefix-wrong`). And even
-- where the final answer ignores the order, the read does not: the same items in another
-- order, cut at the same place. One final total, two different reads.
total-commutes : Laws.Commutes total
total-commutes s x y = trans (+-assoc s x y) (trans (cong (s +_) (+-comm x y)) (sym (+-assoc s y x)))
  where
  +-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)
  +-zero : ∀ a → a + 0 ≡ a
  +-zero zero    = refl
  +-zero (suc a) = cong suc (+-zero a)
  +-suc′ : ∀ m n → m + suc n ≡ suc (m + n)
  +-suc′ zero    n = refl
  +-suc′ (suc m) n = cong suc (+-suc′ m n)
  +-comm : ∀ a b → a + b ≡ b + a
  +-comm zero    b = sym (+-zero b)
  +-comm (suc a) b = trans (cong suc (+-comm a b)) (sym (+-suc′ b a))

read-sees-segmentation :
    ((1 ∷ []) ++ (2 ∷ []) ↭ (2 ∷ []) ++ (1 ∷ []))
  × (feed total (feed total 0 (1 ∷ [])) (2 ∷ []) ≡ feed total (feed total 0 (2 ∷ [])) (1 ∷ []))
  × (feed total 0 (1 ∷ []) ≢ feed total 0 (2 ∷ []))
read-sees-segmentation = ↭-swap 1 2 ↭-refl , refl , λ ()

-- THE LAW MUST HOLD AT EVERY STATE. A state that totals while its flag is down and keeps
-- the last item once it is up. From the unit (flag down) the flag never rises, so every
-- history from the unit is blind to order; a held state with the flag up is not.
flagged : Bool × ℕ → ℕ → Bool × ℕ
flagged (false , n) x = false , n + x
flagged (true  , n) x = true , x

from-unit-total : (n : ℕ) (xs : List ℕ) → feed flagged (false , n) xs ≡ (false , feed total n xs)
from-unit-total n []       = refl
from-unit-total n (x ∷ xs) = from-unit-total (n + x) xs

unit-orbit-blind : {xs ys : List ℕ} → xs ↭ ys → feed flagged (false , 0) xs ≡ feed flagged (false , 0) ys
unit-orbit-blind {xs} {ys} p =
  trans (from-unit-total 0 xs)
        (trans (cong (false ,_) (Laws.blind-to-order total total-commutes 0 p)) (sym (from-unit-total 0 ys)))

unit-orbit-not-enough : feed flagged (true , 0) (1 ∷ 2 ∷ []) ≢ feed flagged (true , 0) (2 ∷ 1 ∷ [])
unit-orbit-not-enough ()
