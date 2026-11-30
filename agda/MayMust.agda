{-# OPTIONS --without-K --safe #-}

-- THE PENDING VARIANT: A FOLD REFUSED EXACTLY WHEN `ends` IS NOT A BEHAVIOUR (a MAY
-- property, "it can end"), beside the ⊆ lattice `execution.rs` has now (a MUST property,
-- "every behaviour is accepted").
--
-- A need is a list of sets each of which the stream must MEET (it may show one of its
-- atoms), and a set it must stay INSIDE. The owner's (required, forbidden) atoms are the
-- case where each set to meet is one atom and the set to stay inside is the complement of
-- the forbidden ones (`rf-embeds`).
--
--   pull-exact       pulled back through a relation R (existential preimage for each set to
--                    meet, universal preimage for the set to stay inside), a need holds
--                    before exactly when it holds after: image R P ⊨ n ⇔ P ⊨ pull R n.
--   meet2-exact      the meet of two needs (lists appended, insides intersected) is exact.
--   pull-⨾, pull-meet   pulling back composes, and commutes with meets.
--   plain-embeds     a ⊆ need is the case with nothing to meet; its pullback is pre∀.
--   pre∃-no-meet     why the sets to meet are a LIST: pre∃ does not keep ∩, so two
--                    "may" requirements pulled back are not one.
--   rf-not-closed    the (required, forbidden) atoms are NOT closed under pullback: "it can
--                    go on for ever" pulled back through `cycle` is "it can end or go on",
--                    which no (required, forbidden) pair says.
--   rf-enough-for-folds   ... but "it can end" pulled back through any of the five tables of
--                    `execution.rs` is {ends} or everything: one required atom suffices
--                    for folds.
--   fold-may, fold-must, differ-*   where the two folds disagree, set by set, and the
--                    stream/consumer pairs of the crate that show it.

module MayMust where

open import Prelude
open import Lattice
open import Behaviour using (stopLit)

⊥-elim : {A : Set} → ⊥ → A
⊥-elim ()

data All {A : Set} (P : A → Set) : List A → Set where
  []  : All P []
  _∷_ : ∀ {x xs} → P x → All P xs → All P (x ∷ xs)

map : {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

all-++ : {A : Set} {P : A → Set} (xs ys : List A) → All P (xs ++ ys) ⇔ (All P xs × All P ys)
all-++ []       ys = (λ a → [] , a) , snd
all-++ (x ∷ xs) ys =
    (λ { (p ∷ ps) → let (l , r) = fst (all-++ xs ys) ps in (p ∷ l) , r })
  , (λ { ((p ∷ l) , r) → p ∷ snd (all-++ xs ys) (l , r) })

record Need2 : Set where
  constructor ⟪_,_⟫
  field
    musts   : List Fin   -- each must be met: the stream may show one of its atoms
    allowed : Fin        -- every behaviour must be in it
open Need2 public

Acc : Fin → Need2 → Set
Acc P n = All (Meets P) (musts n) × P ⊆ allowed n

pull : Rel → Need2 → Need2
pull R n = ⟪ map (pre∃ R) (musts n) , pre∀ R (allowed n) ⟫

meet2 : Need2 → Need2 → Need2
meet2 n₁ n₂ = ⟪ musts n₁ ++ musts n₂ , allowed n₁ ∩ allowed n₂ ⟫

pull-musts : ∀ R P ms → All (Meets (image R P)) ms ⇔ All (Meets P) (map (pre∃ R) ms)
pull-musts R P []       = (λ _ → []) , (λ _ → [])
pull-musts R P (M ∷ ms) =
    (λ { (m ∷ rest) → fst (transpose∃ R P M) m ∷ fst (pull-musts R P ms) rest })
  , (λ { (m ∷ rest) → snd (transpose∃ R P M) m ∷ snd (pull-musts R P ms) rest })

-- THE PULLBACK IS EXACT, part by part: the sets to meet by transposition, the set to stay
-- inside by the Galois connection.
pull-exact : ∀ R P n → Acc (image R P) n ⇔ Acc P (pull R n)
pull-exact R P n =
    (λ { (ms , al) → fst (pull-musts R P (musts n)) ms , fst (galois R P (allowed n)) al })
  , (λ { (ms , al) → snd (pull-musts R P (musts n)) ms , snd (galois R P (allowed n)) al })

meet2-exact : ∀ P n₁ n₂ → Acc P (meet2 n₁ n₂) ⇔ (Acc P n₁ × Acc P n₂)
meet2-exact P n₁ n₂ =
    (λ { (ms , al) → let (m₁ , m₂) = fst (all-++ (musts n₁) (musts n₂)) ms
                         (a₁ , a₂) = fst (meet-exact P (allowed n₁) (allowed n₂)) al
                     in (m₁ , a₁) , (m₂ , a₂) })
  , (λ { ((m₁ , a₁) , (m₂ , a₂)) → snd (all-++ (musts n₁) (musts n₂)) (m₁ , m₂)
                                 , snd (meet-exact P (allowed n₁) (allowed n₂)) (a₁ , a₂) })

-- Acceptance depends only on the set's members.
meets-≐ : ∀ {P Q M} → P ≐ Q → Meets P M → Meets Q M
meets-≐ (pq , _) (a , pa , ma) = a , pq a pa , ma

all-meets-≐ : ∀ {P Q} ms → P ≐ Q → All (Meets P) ms → All (Meets Q) ms
all-meets-≐ []       e []       = []
all-meets-≐ (M ∷ ms) e (m ∷ ps) = meets-≐ e m ∷ all-meets-≐ ms e ps

acc-≐ : ∀ {P Q} n → P ≐ Q → Acc P n → Acc Q n
acc-≐ n e (ms , al) = all-meets-≐ (musts n) e ms , ⊆-trans (snd e) al

≐-sym : ∀ {P Q} → P ≐ Q → Q ≐ P
≐-sym (a , b) = b , a

pull-⨾ : ∀ R S P n → Acc P (pull (R ⨾ S) n) ⇔ Acc P (pull R (pull S n))
pull-⨾ R S P n =
    (λ a → fst (pull-exact R P (pull S n)) (fst (pull-exact S (image R P) n)
             (acc-≐ n (image-⨾ R S P) (snd (pull-exact (R ⨾ S) P n) a))))
  , (λ a → fst (pull-exact (R ⨾ S) P n) (acc-≐ n (≐-sym (image-⨾ R S P))
             (snd (pull-exact S (image R P) n) (snd (pull-exact R P (pull S n)) a))))

pull-meet : ∀ R P n₁ n₂ → Acc P (pull R (meet2 n₁ n₂)) ⇔ Acc P (meet2 (pull R n₁) (pull R n₂))
pull-meet R P n₁ n₂ =
    (λ a → let (x₁ , x₂) = fst (meet2-exact (image R P) n₁ n₂) (snd (pull-exact R P (meet2 n₁ n₂)) a)
           in snd (meet2-exact P (pull R n₁) (pull R n₂)) (fst (pull-exact R P n₁) x₁ , fst (pull-exact R P n₂) x₂))
  , (λ a → let (y₁ , y₂) = fst (meet2-exact P (pull R n₁) (pull R n₂)) a
           in fst (pull-exact R P (meet2 n₁ n₂)) (snd (meet2-exact (image R P) n₁ n₂)
                (snd (pull-exact R P n₁) y₁ , snd (pull-exact R P n₂) y₂)))

-- The ⊆ lattice is the case with nothing to meet.
plain-embeds : ∀ P N → Acc P ⟪ [] , N ⟫ ⇔ P ⊆ N
plain-embeds P N = snd , (λ p → [] , p)

plain-pull : ∀ R N → pull R ⟪ [] , N ⟫ ≡ ⟪ [] , pre∀ R N ⟫
plain-pull R N = refl

-- pre∃ keeps joins but not meets: through `Taking`, "may end" and "may stall" each hold of
-- a stalling input, and "may end and stall at once" does not. So the sets to meet are kept
-- as a list, not intersected.
pre∃-no-meet : (stalls ∈ pre∃ taking alwaysEnds ∩ pre∃ taking alwaysStalls)
             × (stalls ∉ pre∃ taking (alwaysEnds ∩ alwaysStalls))
pre∃-no-meet = tt , (λ ())

------------------------------------------------------------------------
-- The owner's encoding: required atoms (each must be possible) and forbidden atoms.

record RF : Set where
  constructor rf
  field
    req forb : Fin

AccRF : Fin → RF → Set
AccRF P (rf req forb) = (req ⊆ P) × (∀ a → a ∈ P → a ∈ forb → ⊥)

compl : Fin → Fin
compl ⟨ a , b , c ⟩ = ⟨ not a , not b , not c ⟩

single : Atom → Fin
single ends   = alwaysEnds
single stalls = alwaysStalls
single never  = neverEnds

∈-single : ∀ a → a ∈ single a
∈-single ends   = tt
∈-single stalls = tt
∈-single never  = tt

single-∈ : ∀ a b → b ∈ single a → b ≡ a
single-∈ ends   ends   _ = refl
single-∈ stalls stalls _ = refl
single-∈ never  never  _ = refl
single-∈ ends   stalls ()
single-∈ ends   never  ()
single-∈ stalls ends   ()
single-∈ stalls never  ()
single-∈ never  ends   ()
single-∈ never  stalls ()

singles : Fin → List Fin
singles ⟨ a , b , c ⟩ = pick a ends (pick b stalls (pick c never []))
  where
  pick : Bool → Atom → List Fin → List Fin
  pick true  x l = single x ∷ l
  pick false x l = l

bit-compl : ∀ F a → bit (compl F) a ≡ not (bit F a)
bit-compl ⟨ _ , _ , _ ⟩ ends   = refl
bit-compl ⟨ _ , _ , _ ⟩ stalls = refl
bit-compl ⟨ _ , _ , _ ⟩ never  = refl

toNeed2 : RF → Need2
toNeed2 (rf req forb) = ⟪ singles req , compl forb ⟫

meets-single : ∀ P a → Meets P (single a) ⇔ a ∈ P
meets-single P a = (λ { (b , pb , sb) → subst (_∈ P) (single-∈ a b sb) pb }) , (λ m → a , m , ∈-single a)

-- `singles req` asks exactly that each atom of req be possible.
singles-exact : ∀ P req → All (Meets P) (singles req) ⇔ req ⊆ P
singles-exact P ⟨ a , b , c ⟩ = to a b c , from a b c
  where
  to : ∀ a b c → All (Meets P) (singles ⟨ a , b , c ⟩) → ⟨ a , b , c ⟩ ⊆ P
  to true  true  true  (x ∷ y ∷ z ∷ []) = λ { ends _ → fst (meets-single P ends) x ; stalls _ → fst (meets-single P stalls) y ; never _ → fst (meets-single P never) z }
  to true  true  false (x ∷ y ∷ [])     = λ { ends _ → fst (meets-single P ends) x ; stalls _ → fst (meets-single P stalls) y ; never () }
  to true  false true  (x ∷ z ∷ [])     = λ { ends _ → fst (meets-single P ends) x ; stalls () ; never _ → fst (meets-single P never) z }
  to true  false false (x ∷ [])         = λ { ends _ → fst (meets-single P ends) x ; stalls () ; never () }
  to false true  true  (y ∷ z ∷ [])     = λ { ends () ; stalls _ → fst (meets-single P stalls) y ; never _ → fst (meets-single P never) z }
  to false true  false (y ∷ [])         = λ { ends () ; stalls _ → fst (meets-single P stalls) y ; never () }
  to false false true  (z ∷ [])         = λ { ends () ; stalls () ; never _ → fst (meets-single P never) z }
  to false false false []               = λ { ends () ; stalls () ; never () }
  from : ∀ a b c → ⟨ a , b , c ⟩ ⊆ P → All (Meets P) (singles ⟨ a , b , c ⟩)
  from true  true  true  p = snd (meets-single P ends) (p ends tt) ∷ snd (meets-single P stalls) (p stalls tt) ∷ snd (meets-single P never) (p never tt) ∷ []
  from true  true  false p = snd (meets-single P ends) (p ends tt) ∷ snd (meets-single P stalls) (p stalls tt) ∷ []
  from true  false true  p = snd (meets-single P ends) (p ends tt) ∷ snd (meets-single P never) (p never tt) ∷ []
  from true  false false p = snd (meets-single P ends) (p ends tt) ∷ []
  from false true  true  p = snd (meets-single P stalls) (p stalls tt) ∷ snd (meets-single P never) (p never tt) ∷ []
  from false true  false p = snd (meets-single P stalls) (p stalls tt) ∷ []
  from false false true  p = snd (meets-single P never) (p never tt) ∷ []
  from false false false p = []

rf-embeds : ∀ P x → AccRF P x ⇔ Acc P (toNeed2 x)
rf-embeds P (rf req forb) =
    (λ { (r , f) → snd (singles-exact P req) r
                 , (λ a m → subst T (sym (bit-compl forb a)) (not-T (f a m))) })
  , (λ { (ms , al) → fst (singles-exact P req) ms
                   , (λ a m fm → T-not (subst T (bit-compl forb a) (al a m)) fm) })

-- "It can go on for ever" (a server that only asks that), pulled back through `cycle`.
mayServer : Need2
mayServer = ⟪ neverEnds ∷ [] , anyEnding ⟫

pulled-cycle : pull cycling mayServer ≡ ⟪ neverStalls ∷ [] , anyEnding ⟫
pulled-cycle = refl

-- THEOREM. No (required, forbidden) pair accepts what that pullback accepts.
rf-not-closed : ¬ (Σ RF λ x → ∀ P → AccRF P x ⇔ Acc P (pull cycling mayServer))
rf-not-closed (rf req forb , eq) =
  let e-ok  = snd (eq alwaysEnds)   ((ends , tt , tt) ∷ [] , (λ { ends _ → tt ; stalls () ; never () }))
      n-ok  = snd (eq neverEnds)    ((never , tt , tt) ∷ [] , (λ { ends () ; stalls () ; never _ → tt }))
      es-ok = snd (eq endsOrStalls) ((ends , tt , tt) ∷ [] , (λ { ends _ → tt ; stalls _ → tt ; never () }))
      req-empty : ∀ a → a ∈ req → ⊥
      req-empty = λ a m → nowhere a (fst e-ok a m) (fst n-ok a m)
      s-ok : AccRF alwaysStalls (rf req forb)
      s-ok = (λ a m → ⊥-elim (req-empty a m)) , (λ { ends () ; stalls _ f → snd es-ok stalls tt f ; never () })
      refused-s : ¬ Acc alwaysStalls (pull cycling mayServer)
      refused-s = λ { (((ends , () , _)) ∷ [] , _) ; ((stalls , _ , ()) ∷ [] , _) ; ((never , () , _) ∷ [] , _) }
  in refused-s (fst (eq alwaysStalls) s-ok)
  where
  nowhere : ∀ a → a ∈ alwaysEnds → a ∈ neverEnds → ⊥
  nowhere ends   _ ()
  nowhere stalls ()
  nowhere never  ()

-- ... but "it can end", pulled back through each table of `execution.rs` (and the literal
-- stop), is {ends} or everything, and everything stays everything: one required atom
-- suffices for a fold after any chain of these adapters.
rf-enough-for-folds :
    (pre∃ taking alwaysEnds ≡ anyEnding) × (pre∃ filtering alwaysEnds ≡ alwaysEnds)
  × (pre∃ stopping alwaysEnds ≡ anyEnding) × (pre∃ cycling alwaysEnds ≡ alwaysEnds)
  × (pre∃ keeping alwaysEnds ≡ alwaysEnds) × (pre∃ stopLit alwaysEnds ≡ anyEnding)
  × (pre∃ taking anyEnding ≡ anyEnding) × (pre∃ filtering anyEnding ≡ anyEnding)
  × (pre∃ stopping anyEnding ≡ anyEnding) × (pre∃ cycling anyEnding ≡ anyEnding)
  × (pre∃ keeping anyEnding ≡ anyEnding) × (pre∃ stopLit anyEnding ≡ anyEnding)
rf-enough-for-folds = refl , refl , refl , refl , refl , refl , refl , refl , refl , refl , refl , refl

------------------------------------------------------------------------
-- The two folds.

-- may: "it can end", nothing forbidden.
foldMay : Need2
foldMay = ⟪ alwaysEnds ∷ [] , anyEnding ⟫

-- must: today's `Ends`, every behaviour in {ends, stalls}.
foldMust : Need2
foldMust = ⟪ [] , endsOrStalls ⟫

fold-may : ∀ P → Acc P foldMay ⇔ ends ∈ P
fold-may P = (λ { (m ∷ [] , _) → fst (meets-single P ends) m })
           , (λ m → (ends , m , tt) ∷ [] , (λ { ends _ → tt ; stalls _ → tt ; never _ → tt }))

fold-must : ∀ P → Acc P foldMust ⇔ P ⊆ endsOrStalls
fold-must P = plain-embeds P endsOrStalls

-- The server, in the may/must form: "it can go on for ever" and nothing else, which for a
-- stream (a non-empty set) is today's ⊆ {never}.
serverMM : Need2
serverMM = ⟪ neverEnds ∷ [] , neverEnds ⟫

server-same : ∀ P → NonEmpty P → Acc P serverMM ⇔ P ⊆ neverEnds
server-same P (a , pa) = snd , (λ p → (a , pa , p a pa) ∷ [] , p)

-- The two folds as bits, and where they disagree, set by set.
accMust accMay : Fin → Bool
accMust P = sub? P endsOrStalls
accMay  P = h P

record Verdict : Set where
  constructor verdict
  field must may : Bool

verdicts : Fin → Verdict
verdicts P = verdict (accMust P) (accMay P)

-- Agree: {ends} {ends,stalls} accepted; {never} {stalls,never} refused.
agree : (verdicts alwaysEnds ≡ verdict true true) × (verdicts endsOrStalls ≡ verdict true true)
      × (verdicts neverEnds ≡ verdict false false) × (verdicts stallsOrEndless ≡ verdict false false)
agree = refl , refl , refl , refl

-- Differ: {stalls} (must accepts, may refuses); {ends,never} and all three (must refuses,
-- may accepts).
differ : (verdicts alwaysStalls ≡ verdict true false) × (verdicts neverStalls ≡ verdict false true)
       × (verdicts anyEnding ≡ verdict false true)
differ = refl , refl , refl

-- Pairs of the crate (stream, then a fold such as `count`):
-- `vec![1, 2].into_iter().cycle().count()`: hangs unless empty; must refuses, may accepts.
differ-cycle : verdicts (image cycling alwaysEnds) ≡ verdict false true
differ-cycle = refl
-- `vec.into_iter().flat_map(|_| forever(..)).count()`: hangs unless empty; must refuses, may accepts.
differ-flat-forever : verdicts (flattenedF alwaysEnds neverEnds) ≡ verdict false true
differ-flat-forever = refl
-- `vec.merge(vec.cycle())`, folded: must refuses, may accepts.
differ-merge-cycle : verdicts (mergedF alwaysEnds neverStalls) ≡ verdict false true
differ-merge-cycle = refl
-- `declare::<AnyEnding>(..).count()`: must refuses, may accepts.
differ-any-claim : verdicts anyEnding ≡ verdict false true
differ-any-claim = refl
-- A stream that always stalls (`declare::<AlwaysStalls>`, any filter, zip or cycle of it):
-- must accepts a fold that never returns, may refuses it.
differ-stall-only : (verdicts (image filtering alwaysStalls) ≡ verdict true false)
                  × (verdicts (zippedF alwaysStalls alwaysStalls) ≡ verdict true false)
                  × (verdicts (image cycling alwaysStalls) ≡ verdict true false)
differ-stall-only = refl , refl , refl
-- `forever(..).take_while(p).count()`, through the LITERAL stop {ends, never}: must
-- refuses, may accepts. Through Rust's `Stopping` (a stop that may not come is a stall)
-- both accept: the convention is what lets ⊆ accept a stop over an endless stream, and the
-- may form accepts it without the convention.
differ-take-while : (verdicts (image stopLit neverEnds) ≡ verdict false true)
                  × (verdicts (image stopping neverEnds) ≡ verdict true true)
differ-take-while = refl , refl
-- `forever(..).try_fold(state)`: Ends pulled back through the literal stop refuses a
-- stream that never ends; "it can end" pulled back accepts it (the state may refuse).
differ-try-fold : (never ∉ pre∀ stopLit endsOrStalls) × (never ∈ pre∃ stopLit alwaysEnds)
differ-try-fold = (λ ()) , tt

-- Pairs on which both agree:
-- `forever(..).count()` refused; `forever(..).filter(p).count()` refused;
-- `from_std(0..).count()` ACCEPTED by both (from_std claims {ends, stalls} at HEAD, so the
-- owner's example "from_std(0..).fold(Count) refused" holds of `(0..)` read through
-- `std_iters` (RangeFrom: NeverEnds), not of `from_std(0..)`);
-- `vec.zip(forever)` and `forever.take(n)` accepted; `Pair(Server, count())` over forever
-- ({stalls, never}) refused; `Pair(Server, take_first())` over forever accepted.
both-agree : (verdicts neverEnds ≡ verdict false false)
           × (verdicts (image filtering neverEnds) ≡ verdict false false)
           × (verdicts endsOrStalls ≡ verdict true true)
           × (verdicts (zippedF alwaysEnds neverEnds) ≡ verdict true true)
           × (verdicts (image taking neverEnds) ≡ verdict true true)
           × (verdicts (mergedF endsOrStalls neverEnds) ≡ verdict false false)
           × (verdicts (mergedF endsOrStalls alwaysEnds) ≡ verdict true true)
both-agree = refl , refl , refl , refl , refl , refl , refl
