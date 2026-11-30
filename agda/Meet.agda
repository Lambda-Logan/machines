{-# OPTIONS --without-K --safe #-}

-- WHAT A HISTORY TYPESTATE WOULD TRACK: `Chained` and `Satisfies`, clause by clause, on the
-- lattice `execution.rs` now has. The idempotence and order tables below were GENERATED (by
-- scripts/gen_meet.py, one `refl` per case) from `execution.rs`'s `And` and `OrderMetBy`
-- impls, and are unchanged; finiteness and exit come from `Lattice` (the powerset of three
-- atoms, and two bits). `Per` is modelled one level deep, over the two plain orders.
--
--   each⇒chained-meets  a need met by each of two streams is met by their chain, in every
--                       clause. So checking each segment of a history checks the history.
--   chained-meets⇒each  the converse, in idempotence, order and exit;
--   chained-not-meet    ... and NOT in finiteness: `vec![1].chain(forever)` meets a server's
--                       need and `vec![1]` does not; a first stream that stalls hides the
--                       second (`Behaviour.chain-converse-fails-*`).
--   plain-is-unit       Chained(Plain, G) = G = Chained(G, Plain): the deferred `Empty`, the
--                       unit of `Chained`, is `Plain` as far as `Chained` goes.
--   plain-not-top       `Plain` is NOT the top of the order any more: it meets no server.
--   plain-top-but-finiteness   ... it is in idempotence, order and exit.
--   chained-idem        Chained(G, G) = G: a history of like segments has one type.
--   flattened-literal   for unkeyed orders, `Flattened` over a literal list of segments
--                       (Plain) is `Chained` in idempotence, order and exit, and in
--                       finiteness adds `ends` (the list may be empty); over segments that
--                       may be redelivered it keeps no order (`RetryBlocks`).
--   flattened-forever   infinitely many segments: the history never gives `None`.

module Meet where

open import Prelude
open import Lattice
  using (T; _∧_; _∨_; T-∧; ∧-T; Fin; ⟨_,_,_⟩; _⊆_; _∪_; Atom; ends; stalls; never; _∈_; ⊆-refl;
         alwaysEnds; neverEnds; endsOrStalls; flattenedF; chainedF; Given; given; Need; need; SatE;
         givenAnd; givenAnd-exact; canExitEarlyG; _⇔_; refuses; needsTrunc; needsWhole; trunc; whole)
open import Behaviour using (chain-each; chain-converse-fails-end; chain-unitˡ; chain-unitʳ; chain-idem; plain-not-top)

------------------------------------------------------------------------
-- Idempotence.
data Uniq : Set where mayRepeat noRetries : Uniq

_≤U_ : Uniq → Uniq → Bool
mayRepeat ≤U _         = true
noRetries ≤U noRetries = true
noRetries ≤U mayRepeat = false

_∧U_ : Uniq → Uniq → Uniq
noRetries ∧U noRetries = noRetries
_         ∧U _         = mayRepeat

meet-U : ∀ n g h → (n ≤U (g ∧U h)) ≡ ((n ≤U g) ∧ (n ≤U h))
meet-U mayRepeat mayRepeat mayRepeat = refl
meet-U mayRepeat mayRepeat noRetries = refl
meet-U mayRepeat noRetries mayRepeat = refl
meet-U mayRepeat noRetries noRetries = refl
meet-U noRetries mayRepeat mayRepeat = refl
meet-U noRetries mayRepeat noRetries = refl
meet-U noRetries noRetries mayRepeat = refl
meet-U noRetries noRetries noRetries = refl

------------------------------------------------------------------------
-- Consistency: `AnyOrder`, `ConsistentOrder`, and `Per<K, V>` over those two.
data Plain′ : Set where anyO consO : Plain′

_≤O_ : Plain′ → Plain′ → Bool
anyO  ≤O _     = true
consO ≤O consO = true
consO ≤O anyO  = false

_∧O_ : Plain′ → Plain′ → Plain′
consO ∧O consO = consO
_     ∧O _     = anyO

data Cons : Set where
  any cons : Cons
  per      : Plain′ → Plain′ → Cons

-- `Le`, impl by impl.
_≤C_ : Cons → Cons → Bool
any     ≤C any       = true                          -- AnyOrder <= AnyOrder
any     ≤C cons      = true                          -- AnyOrder <= ConsistentOrder
any     ≤C per _ _   = true                          -- impl Le<Per<K, V>> for AnyOrder
cons    ≤C any       = false
cons    ≤C cons      = true                          -- ConsistentOrder <= ConsistentOrder
cons    ≤C per k v   = (consO ≤O k) ∧ (consO ≤O v)  -- impl Le<Per<K, V>> for ConsistentOrder
per k v ≤C any       = (k ≤O anyO) ∧ (v ≤O anyO)    -- impl Le<AnyOrder> for Per<K, V>
per _ _ ≤C cons      = true                          -- impl Le<ConsistentOrder> for Per<K, V>
per k v ≤C per k′ v′ = (k ≤O k′) ∧ (v ≤O v′)        -- impl Le<Per<K2, V2>> for Per<K, V>

-- `And`, impl by impl.
_∧C_ : Cons → Cons → Cons
any     ∧C any       = any
any     ∧C cons      = any
cons    ∧C any       = any
cons    ∧C cons      = cons
any     ∧C per _ _   = any
per _ _ ∧C any       = any
cons    ∧C per k v   = per k v
per k v ∧C cons      = per k v
per k v ∧C per k′ v′ = per (k ∧O k′) (v ∧O v′)

meet-C : ∀ n g h → (n ≤C (g ∧C h)) ≡ ((n ≤C g) ∧ (n ≤C h))
meet-C any any any = refl
meet-C any any cons = refl
meet-C any any (per anyO anyO) = refl
meet-C any any (per anyO consO) = refl
meet-C any any (per consO anyO) = refl
meet-C any any (per consO consO) = refl
meet-C any cons any = refl
meet-C any cons cons = refl
meet-C any cons (per anyO anyO) = refl
meet-C any cons (per anyO consO) = refl
meet-C any cons (per consO anyO) = refl
meet-C any cons (per consO consO) = refl
meet-C any (per anyO anyO) any = refl
meet-C any (per anyO anyO) cons = refl
meet-C any (per anyO anyO) (per anyO anyO) = refl
meet-C any (per anyO anyO) (per anyO consO) = refl
meet-C any (per anyO anyO) (per consO anyO) = refl
meet-C any (per anyO anyO) (per consO consO) = refl
meet-C any (per anyO consO) any = refl
meet-C any (per anyO consO) cons = refl
meet-C any (per anyO consO) (per anyO anyO) = refl
meet-C any (per anyO consO) (per anyO consO) = refl
meet-C any (per anyO consO) (per consO anyO) = refl
meet-C any (per anyO consO) (per consO consO) = refl
meet-C any (per consO anyO) any = refl
meet-C any (per consO anyO) cons = refl
meet-C any (per consO anyO) (per anyO anyO) = refl
meet-C any (per consO anyO) (per anyO consO) = refl
meet-C any (per consO anyO) (per consO anyO) = refl
meet-C any (per consO anyO) (per consO consO) = refl
meet-C any (per consO consO) any = refl
meet-C any (per consO consO) cons = refl
meet-C any (per consO consO) (per anyO anyO) = refl
meet-C any (per consO consO) (per anyO consO) = refl
meet-C any (per consO consO) (per consO anyO) = refl
meet-C any (per consO consO) (per consO consO) = refl
meet-C cons any any = refl
meet-C cons any cons = refl
meet-C cons any (per anyO anyO) = refl
meet-C cons any (per anyO consO) = refl
meet-C cons any (per consO anyO) = refl
meet-C cons any (per consO consO) = refl
meet-C cons cons any = refl
meet-C cons cons cons = refl
meet-C cons cons (per anyO anyO) = refl
meet-C cons cons (per anyO consO) = refl
meet-C cons cons (per consO anyO) = refl
meet-C cons cons (per consO consO) = refl
meet-C cons (per anyO anyO) any = refl
meet-C cons (per anyO anyO) cons = refl
meet-C cons (per anyO anyO) (per anyO anyO) = refl
meet-C cons (per anyO anyO) (per anyO consO) = refl
meet-C cons (per anyO anyO) (per consO anyO) = refl
meet-C cons (per anyO anyO) (per consO consO) = refl
meet-C cons (per anyO consO) any = refl
meet-C cons (per anyO consO) cons = refl
meet-C cons (per anyO consO) (per anyO anyO) = refl
meet-C cons (per anyO consO) (per anyO consO) = refl
meet-C cons (per anyO consO) (per consO anyO) = refl
meet-C cons (per anyO consO) (per consO consO) = refl
meet-C cons (per consO anyO) any = refl
meet-C cons (per consO anyO) cons = refl
meet-C cons (per consO anyO) (per anyO anyO) = refl
meet-C cons (per consO anyO) (per anyO consO) = refl
meet-C cons (per consO anyO) (per consO anyO) = refl
meet-C cons (per consO anyO) (per consO consO) = refl
meet-C cons (per consO consO) any = refl
meet-C cons (per consO consO) cons = refl
meet-C cons (per consO consO) (per anyO anyO) = refl
meet-C cons (per consO consO) (per anyO consO) = refl
meet-C cons (per consO consO) (per consO anyO) = refl
meet-C cons (per consO consO) (per consO consO) = refl
meet-C (per anyO anyO) any any = refl
meet-C (per anyO anyO) any cons = refl
meet-C (per anyO anyO) any (per anyO anyO) = refl
meet-C (per anyO anyO) any (per anyO consO) = refl
meet-C (per anyO anyO) any (per consO anyO) = refl
meet-C (per anyO anyO) any (per consO consO) = refl
meet-C (per anyO anyO) cons any = refl
meet-C (per anyO anyO) cons cons = refl
meet-C (per anyO anyO) cons (per anyO anyO) = refl
meet-C (per anyO anyO) cons (per anyO consO) = refl
meet-C (per anyO anyO) cons (per consO anyO) = refl
meet-C (per anyO anyO) cons (per consO consO) = refl
meet-C (per anyO anyO) (per anyO anyO) any = refl
meet-C (per anyO anyO) (per anyO anyO) cons = refl
meet-C (per anyO anyO) (per anyO anyO) (per anyO anyO) = refl
meet-C (per anyO anyO) (per anyO anyO) (per anyO consO) = refl
meet-C (per anyO anyO) (per anyO anyO) (per consO anyO) = refl
meet-C (per anyO anyO) (per anyO anyO) (per consO consO) = refl
meet-C (per anyO anyO) (per anyO consO) any = refl
meet-C (per anyO anyO) (per anyO consO) cons = refl
meet-C (per anyO anyO) (per anyO consO) (per anyO anyO) = refl
meet-C (per anyO anyO) (per anyO consO) (per anyO consO) = refl
meet-C (per anyO anyO) (per anyO consO) (per consO anyO) = refl
meet-C (per anyO anyO) (per anyO consO) (per consO consO) = refl
meet-C (per anyO anyO) (per consO anyO) any = refl
meet-C (per anyO anyO) (per consO anyO) cons = refl
meet-C (per anyO anyO) (per consO anyO) (per anyO anyO) = refl
meet-C (per anyO anyO) (per consO anyO) (per anyO consO) = refl
meet-C (per anyO anyO) (per consO anyO) (per consO anyO) = refl
meet-C (per anyO anyO) (per consO anyO) (per consO consO) = refl
meet-C (per anyO anyO) (per consO consO) any = refl
meet-C (per anyO anyO) (per consO consO) cons = refl
meet-C (per anyO anyO) (per consO consO) (per anyO anyO) = refl
meet-C (per anyO anyO) (per consO consO) (per anyO consO) = refl
meet-C (per anyO anyO) (per consO consO) (per consO anyO) = refl
meet-C (per anyO anyO) (per consO consO) (per consO consO) = refl
meet-C (per anyO consO) any any = refl
meet-C (per anyO consO) any cons = refl
meet-C (per anyO consO) any (per anyO anyO) = refl
meet-C (per anyO consO) any (per anyO consO) = refl
meet-C (per anyO consO) any (per consO anyO) = refl
meet-C (per anyO consO) any (per consO consO) = refl
meet-C (per anyO consO) cons any = refl
meet-C (per anyO consO) cons cons = refl
meet-C (per anyO consO) cons (per anyO anyO) = refl
meet-C (per anyO consO) cons (per anyO consO) = refl
meet-C (per anyO consO) cons (per consO anyO) = refl
meet-C (per anyO consO) cons (per consO consO) = refl
meet-C (per anyO consO) (per anyO anyO) any = refl
meet-C (per anyO consO) (per anyO anyO) cons = refl
meet-C (per anyO consO) (per anyO anyO) (per anyO anyO) = refl
meet-C (per anyO consO) (per anyO anyO) (per anyO consO) = refl
meet-C (per anyO consO) (per anyO anyO) (per consO anyO) = refl
meet-C (per anyO consO) (per anyO anyO) (per consO consO) = refl
meet-C (per anyO consO) (per anyO consO) any = refl
meet-C (per anyO consO) (per anyO consO) cons = refl
meet-C (per anyO consO) (per anyO consO) (per anyO anyO) = refl
meet-C (per anyO consO) (per anyO consO) (per anyO consO) = refl
meet-C (per anyO consO) (per anyO consO) (per consO anyO) = refl
meet-C (per anyO consO) (per anyO consO) (per consO consO) = refl
meet-C (per anyO consO) (per consO anyO) any = refl
meet-C (per anyO consO) (per consO anyO) cons = refl
meet-C (per anyO consO) (per consO anyO) (per anyO anyO) = refl
meet-C (per anyO consO) (per consO anyO) (per anyO consO) = refl
meet-C (per anyO consO) (per consO anyO) (per consO anyO) = refl
meet-C (per anyO consO) (per consO anyO) (per consO consO) = refl
meet-C (per anyO consO) (per consO consO) any = refl
meet-C (per anyO consO) (per consO consO) cons = refl
meet-C (per anyO consO) (per consO consO) (per anyO anyO) = refl
meet-C (per anyO consO) (per consO consO) (per anyO consO) = refl
meet-C (per anyO consO) (per consO consO) (per consO anyO) = refl
meet-C (per anyO consO) (per consO consO) (per consO consO) = refl
meet-C (per consO anyO) any any = refl
meet-C (per consO anyO) any cons = refl
meet-C (per consO anyO) any (per anyO anyO) = refl
meet-C (per consO anyO) any (per anyO consO) = refl
meet-C (per consO anyO) any (per consO anyO) = refl
meet-C (per consO anyO) any (per consO consO) = refl
meet-C (per consO anyO) cons any = refl
meet-C (per consO anyO) cons cons = refl
meet-C (per consO anyO) cons (per anyO anyO) = refl
meet-C (per consO anyO) cons (per anyO consO) = refl
meet-C (per consO anyO) cons (per consO anyO) = refl
meet-C (per consO anyO) cons (per consO consO) = refl
meet-C (per consO anyO) (per anyO anyO) any = refl
meet-C (per consO anyO) (per anyO anyO) cons = refl
meet-C (per consO anyO) (per anyO anyO) (per anyO anyO) = refl
meet-C (per consO anyO) (per anyO anyO) (per anyO consO) = refl
meet-C (per consO anyO) (per anyO anyO) (per consO anyO) = refl
meet-C (per consO anyO) (per anyO anyO) (per consO consO) = refl
meet-C (per consO anyO) (per anyO consO) any = refl
meet-C (per consO anyO) (per anyO consO) cons = refl
meet-C (per consO anyO) (per anyO consO) (per anyO anyO) = refl
meet-C (per consO anyO) (per anyO consO) (per anyO consO) = refl
meet-C (per consO anyO) (per anyO consO) (per consO anyO) = refl
meet-C (per consO anyO) (per anyO consO) (per consO consO) = refl
meet-C (per consO anyO) (per consO anyO) any = refl
meet-C (per consO anyO) (per consO anyO) cons = refl
meet-C (per consO anyO) (per consO anyO) (per anyO anyO) = refl
meet-C (per consO anyO) (per consO anyO) (per anyO consO) = refl
meet-C (per consO anyO) (per consO anyO) (per consO anyO) = refl
meet-C (per consO anyO) (per consO anyO) (per consO consO) = refl
meet-C (per consO anyO) (per consO consO) any = refl
meet-C (per consO anyO) (per consO consO) cons = refl
meet-C (per consO anyO) (per consO consO) (per anyO anyO) = refl
meet-C (per consO anyO) (per consO consO) (per anyO consO) = refl
meet-C (per consO anyO) (per consO consO) (per consO anyO) = refl
meet-C (per consO anyO) (per consO consO) (per consO consO) = refl
meet-C (per consO consO) any any = refl
meet-C (per consO consO) any cons = refl
meet-C (per consO consO) any (per anyO anyO) = refl
meet-C (per consO consO) any (per anyO consO) = refl
meet-C (per consO consO) any (per consO anyO) = refl
meet-C (per consO consO) any (per consO consO) = refl
meet-C (per consO consO) cons any = refl
meet-C (per consO consO) cons cons = refl
meet-C (per consO consO) cons (per anyO anyO) = refl
meet-C (per consO consO) cons (per anyO consO) = refl
meet-C (per consO consO) cons (per consO anyO) = refl
meet-C (per consO consO) cons (per consO consO) = refl
meet-C (per consO consO) (per anyO anyO) any = refl
meet-C (per consO consO) (per anyO anyO) cons = refl
meet-C (per consO consO) (per anyO anyO) (per anyO anyO) = refl
meet-C (per consO consO) (per anyO anyO) (per anyO consO) = refl
meet-C (per consO consO) (per anyO anyO) (per consO anyO) = refl
meet-C (per consO consO) (per anyO anyO) (per consO consO) = refl
meet-C (per consO consO) (per anyO consO) any = refl
meet-C (per consO consO) (per anyO consO) cons = refl
meet-C (per consO consO) (per anyO consO) (per anyO anyO) = refl
meet-C (per consO consO) (per anyO consO) (per anyO consO) = refl
meet-C (per consO consO) (per anyO consO) (per consO anyO) = refl
meet-C (per consO consO) (per anyO consO) (per consO consO) = refl
meet-C (per consO consO) (per consO anyO) any = refl
meet-C (per consO consO) (per consO anyO) cons = refl
meet-C (per consO consO) (per consO anyO) (per anyO anyO) = refl
meet-C (per consO consO) (per consO anyO) (per anyO consO) = refl
meet-C (per consO consO) (per consO anyO) (per consO anyO) = refl
meet-C (per consO consO) (per consO anyO) (per consO consO) = refl
meet-C (per consO consO) (per consO consO) any = refl
meet-C (per consO consO) (per consO consO) cons = refl
meet-C (per consO consO) (per consO consO) (per anyO anyO) = refl
meet-C (per consO consO) (per consO consO) (per anyO consO) = refl
meet-C (per consO consO) (per consO consO) (per consO anyO) = refl
meet-C (per consO consO) (per consO consO) (per consO consO) = refl

------------------------------------------------------------------------
-- A contract, `Chained` and `Satisfies`.

record Contract : Set where
  constructor ⟪_∣_∣_∣_⟫
  field
    uniq  : Uniq
    cons′ : Cons
    fin   : Fin
    exit  : Given
open Contract

record Needs : Set where
  constructor ⟦_∣_∣_∣_⟧
  field
    nuniq : Uniq
    ncons : Cons
    nfin  : Fin
    nexit : Need

-- `Chained`: only what both guarantee.
chained : Contract → Contract → Contract
chained ⟪ u ∣ c ∣ f ∣ e ⟫ ⟪ u′ ∣ c′ ∣ f′ ∣ e′ ⟫ = ⟪ u ∧U u′ ∣ c ∧C c′ ∣ chainedF f f′ ∣ givenAnd e e′ ⟫

-- `G: Satisfies<N>`, clause by clause.
Sat : Contract → Needs → Set
Sat ⟪ u ∣ c ∣ f ∣ e ⟫ ⟦ nu ∣ nc ∣ nf ∣ ne ⟧ = T (nu ≤U u) × T (nc ≤C c) × (f ⊆ nf) × SatE e ne

-- Every clause but finiteness.
Sat³ : Contract → Needs → Set
Sat³ ⟪ u ∣ c ∣ f ∣ e ⟫ ⟦ nu ∣ nc ∣ nf ∣ ne ⟧ = T (nu ≤U u) × T (nc ≤C c) × SatE e ne

each⇒chained-meets : ∀ g h n → Sat g n → Sat h n → Sat (chained g h) n
each⇒chained-meets ⟪ u ∣ c ∣ f ∣ e ⟫ ⟪ u′ ∣ c′ ∣ f′ ∣ e′ ⟫ ⟦ nu ∣ nc ∣ nf ∣ ne ⟧
                   (u₁ , c₁ , f₁ , e₁) (u₂ , c₂ , f₂ , e₂) =
    subst T (sym (meet-U nu u u′)) (∧-T u₁ u₂)
  , subst T (sym (meet-C nc c c′)) (∧-T c₁ c₂)
  , chain-each f f′ nf f₁ f₂
  , snd (givenAnd-exact e e′ ne) (e₁ , e₂)

chained-meets⇒each : ∀ g h n → Sat³ (chained g h) n → Sat³ g n × Sat³ h n
chained-meets⇒each ⟪ u ∣ c ∣ f ∣ e ⟫ ⟪ u′ ∣ c′ ∣ f′ ∣ e′ ⟫ ⟦ nu ∣ nc ∣ nf ∣ ne ⟧ (pu , pc , pe)
  with T-∧ (subst T (meet-U nu u u′) pu) | T-∧ (subst T (meet-C nc c c′) pc) | fst (givenAnd-exact e e′ ne) pe
... | u₁ , u₂ | c₁ , c₂ | e₁ , e₂ = (u₁ , c₁ , e₁) , (u₂ , c₂ , e₂)

-- `execution::Plain`.
plain : Contract
plain = ⟪ noRetries ∣ cons ∣ alwaysEnds ∣ canExitEarlyG ⟫

-- A server's need: a stream that never ends; nothing else.
server : Needs
server = ⟦ mayRepeat ∣ any ∣ neverEnds ∣ need false false false ⟧

-- Finiteness: the chain meets a need that one of its parts does not.
chained-not-meet : Σ Contract λ g → Σ Contract λ h → Sat (chained g h) server × ¬ Sat g server
chained-not-meet = plain , ⟪ noRetries ∣ cons ∣ neverEnds ∣ canExitEarlyG ⟫
                 , (tt , tt , fst chain-converse-fails-end , ((λ ()) , (λ ()) , (λ ())))
                 , (λ { (_ , _ , f , _) → snd chain-converse-fails-end f })

top-U : ∀ n → (n ≤U noRetries) ≡ true
top-U mayRepeat = refl
top-U noRetries = refl
top-C : ∀ n → (n ≤C cons) ≡ true
top-C any = refl
top-C cons = refl
top-C (per anyO anyO) = refl
top-C (per anyO consO) = refl
top-C (per consO anyO) = refl
top-C (per consO consO) = refl

plain-top-but-finiteness : ∀ n → ¬ T (refuses (Needs.nexit n)) → Sat³ plain n
plain-top-but-finiteness ⟦ nu ∣ nc ∣ nf ∣ need t w x ⟧ nx =
  subst T (sym (top-U nu)) tt , subst T (sym (top-C nc)) tt , (nx , (λ _ → tt) , (λ _ → tt))

plain-is-not-top : ¬ Sat plain server
plain-is-not-top (_ , _ , f , _) = plain-not-top f

unitˡ-U : ∀ g → (noRetries ∧U g) ≡ g
unitˡ-U mayRepeat = refl
unitˡ-U noRetries = refl
unitˡ-C : ∀ g → (cons ∧C g) ≡ g
unitˡ-C any = refl
unitˡ-C cons = refl
unitˡ-C (per anyO anyO) = refl
unitˡ-C (per anyO consO) = refl
unitˡ-C (per consO anyO) = refl
unitˡ-C (per consO consO) = refl
unitʳ-U : ∀ g → (g ∧U noRetries) ≡ g
unitʳ-U mayRepeat = refl
unitʳ-U noRetries = refl
unitʳ-C : ∀ g → (g ∧C cons) ≡ g
unitʳ-C any = refl
unitʳ-C cons = refl
unitʳ-C (per anyO anyO) = refl
unitʳ-C (per anyO consO) = refl
unitʳ-C (per consO anyO) = refl
unitʳ-C (per consO consO) = refl
unit-E : ∀ e → (givenAnd canExitEarlyG e ≡ e) × (givenAnd e canExitEarlyG ≡ e)
unit-E (given true  true)  = refl , refl
unit-E (given true  false) = refl , refl
unit-E (given false true)  = refl , refl
unit-E (given false false) = refl , refl

cong₄ : ∀ {u u′ c c′ f f′ e e′} → u ≡ u′ → c ≡ c′ → f ≡ f′ → e ≡ e′ → ⟪ u ∣ c ∣ f ∣ e ⟫ ≡ ⟪ u′ ∣ c′ ∣ f′ ∣ e′ ⟫
cong₄ refl refl refl refl = refl

plain-is-unitˡ : ∀ g → chained plain g ≡ g
plain-is-unitˡ ⟪ u ∣ c ∣ f ∣ e ⟫ = cong₄ (unitˡ-U u) (unitˡ-C c) (chain-unitˡ f) (fst (unit-E e))

plain-is-unitʳ : ∀ g → chained g plain ≡ g
plain-is-unitʳ ⟪ u ∣ c ∣ f ∣ e ⟫ = cong₄ (unitʳ-U u) (unitʳ-C c) (chain-unitʳ f) (snd (unit-E e))

plain-is-unit : ∀ g → (chained plain g ≡ g) × (chained g plain ≡ g)
plain-is-unit g = plain-is-unitˡ g , plain-is-unitʳ g

idem-U : ∀ g → (g ∧U g) ≡ g
idem-U mayRepeat = refl
idem-U noRetries = refl
idem-C : ∀ g → (g ∧C g) ≡ g
idem-C any = refl
idem-C cons = refl
idem-C (per anyO anyO) = refl
idem-C (per anyO consO) = refl
idem-C (per consO anyO) = refl
idem-C (per consO consO) = refl
idem-E : ∀ e → givenAnd e e ≡ e
idem-E (given true  true)  = refl
idem-E (given true  false) = refl
idem-E (given false true)  = refl
idem-E (given false false) = refl

chained-idem : ∀ g → chained g g ≡ g
chained-idem ⟪ u ∣ c ∣ f ∣ e ⟫ = cong₄ (idem-U u) (idem-C c) (chain-idem f) (idem-E e)

------------------------------------------------------------------------
-- `Flattened`, for unkeyed orders: the outer stream gives segments, each read to its end.
-- Its order is `RetryBlocks`: lost when a segment may be delivered again.

data Unkeyed : Cons → Set where
  any  : Unkeyed any
  cons : Unkeyed cons

retry-blocks : Uniq → Cons → Cons
retry-blocks noRetries c = c
retry-blocks mayRepeat _ = any

flattened : Contract → Contract → Contract
flattened ⟪ u ∣ c ∣ f ∣ e ⟫ ⟪ u′ ∣ c′ ∣ f′ ∣ e′ ⟫ = ⟪ u ∧U u′ ∣ retry-blocks u (c ∧C c′) ∣ flattenedF f f′ ∣ givenAnd e e′ ⟫

-- Segments listed in the program text: `Flattened` is `Chained` folded from `Plain` in
-- idempotence, order and exit; in finiteness the list may be empty, so it also ends.
flattened-literal : ∀ g → Unkeyed (cons′ g)
                  → (uniq (flattened plain g) ≡ uniq (chained plain g))
                  × (cons′ (flattened plain g) ≡ cons′ (chained plain g))
                  × (exit (flattened plain g) ≡ exit (chained plain g))
                  × (fin (flattened plain g) ≡ alwaysEnds ∪ fin g)
flattened-literal ⟪ u ∣ c ∣ ⟨ h , s , e ⟩ ∣ x ⟫ _ = refl , refl , refl , cong₂ (λ a b → ⟨ true , a , b ⟩) (∨-false s) (∨-false e)
  where
  ∨-false : ∀ b → (b ∨ false) ≡ b
  ∨-false true  = refl
  ∨-false false = refl

-- Segments that may be redelivered whole: no order is left, whatever each one had.
flattened-redelivered : ∀ c f e g → Unkeyed c → Unkeyed (cons′ g) → cons′ (flattened ⟪ mayRepeat ∣ c ∣ f ∣ e ⟫ g) ≡ any
flattened-redelivered c f e ⟪ u′ ∣ c′ ∣ f′ ∣ e′ ⟫ _ _ = refl

-- Infinitely many segments: the history never gives `None` (it may stall, if from some
-- point every segment is empty).
flattened-forever : ∀ u c e g → ends ∈ fin (flattened ⟪ u ∣ c ∣ neverEnds ∣ e ⟫ g) → ⊥
flattened-forever u c e ⟪ u′ ∣ c′ ∣ f′ ∣ e′ ⟫ ()
