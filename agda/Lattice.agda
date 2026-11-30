{-# OPTIONS --without-K --safe #-}

-- THE CONTRACT LATTICE OF `execution.rs`, AS IT NOW IS: the finiteness clause is the
-- powerset of three atoms, the exit clause two bits, and an adapter's effect on finiteness
-- a relation on atoms whose image is what it provides and whose universal preimage is what
-- it requires.
--
--   galois           image R P ⊆ N  ⇔  P ⊆ pre∀ R N, for EVERY relation R (`lattice::Image`,
--                    `lattice::Preimage`; Rust tests the 8 × 8 sets of five relations).
--   transpose∃       image R P meets M  ⇔  P meets pre∃ R M (the existential preimage).
--   pre∃-galois      pre∃ R M ⊆ X  ⇔  M ⊆ pre∀ (conv R) X: pre∃ R is the image of the
--                    converse relation, so it is a left adjoint too.
--   image-⨾, pre∀-⨾, pre∃-⨾   composition (`machines::After`): images compose, preimages
--                    compose the other way.
--   pre∀-∩, image-∪, pre∃-∪   right adjoints keep meets, left adjoints keep joins.
--                    (pre∃ does NOT keep meets: `MayMust.pre∃-no-meet`, through `Taking`.)
--   both-image, both-pre∀   `machines::Both` is the relation R ⊔ S: so it is adjoint.
--   then-need        a machine then a consumer: P ⊆ want ∩ pre∀ R N ⇔ P ⊆ want and
--                    image R P ⊆ N: the two plain meets of `then` and of a fold (9e63d73).
--   needMeet-exact, givenAnd-exact   the exit clause: the meet of needs requires what
--                    either does; what two streams give together has the bits both have.
--   folded-galois, parted-galois     `Folded`/`Unfolded` and `Parted`/(its pullback).
--   rust-*           the assertions of `execution.rs`'s tests, by computation.
--
-- The Rust names of each value are given where it is defined. The sets are bit triples
-- (halts, stalls, endless), exactly `Fin<Halts, Stalls, Endless>`.

module Lattice where

open import Prelude

------------------------------------------------------------------------
-- Bits.

infixr 6 _∧_
infixr 5 _∨_

not : Bool → Bool
not true  = false
not false = true

_∧_ : Bool → Bool → Bool
true  ∧ b = b
false ∧ _ = false

_∨_ : Bool → Bool → Bool
true  ∨ _ = true
false ∨ b = b

T : Bool → Set
T true  = ⊤
T false = ⊥

T-∧ : ∀ {a b} → T (a ∧ b) → T a × T b
T-∧ {true} {true} _ = tt , tt
T-∧ {true} {false} ()
T-∧ {false} ()

∧-T : ∀ {a b} → T a → T b → T (a ∧ b)
∧-T {true} {true} _ _ = tt

T-∨ : ∀ {a b} → T (a ∨ b) → T a ⊎ T b
T-∨ {true}          _ = inl tt
T-∨ {false} {true}  _ = inr tt
T-∨ {false} {false} ()

∨-Tˡ : ∀ {a b} → T a → T (a ∨ b)
∨-Tˡ {true} _ = tt

∨-Tʳ : ∀ {a b} → T b → T (a ∨ b)
∨-Tʳ {true}  _ = tt
∨-Tʳ {false} t = t

T-not : ∀ {a} → T (not a) → ¬ T a
T-not {true} () _
T-not {false} _ ()

not-T : ∀ {a} → ¬ T a → T (not a)
not-T {true}  f = f tt
not-T {false} _ = tt

imp : ∀ {a b} → T (not a ∨ b) → T a → T b
imp {true}  t _ = t
imp {false} _ ()

imp-intro : ∀ {a b} → (T a → T b) → T (not a ∨ b)
imp-intro {true}  f = f tt
imp-intro {false} _ = tt

infix 1 _⇔_
_⇔_ : Set → Set → Set
A ⇔ B = (A → B) × (B → A)

------------------------------------------------------------------------
-- Finiteness: a set of behaviours over three atoms.

data Atom : Set where
  ends stalls never : Atom     -- `Halts`, `Stalls`, `Endless`

record Fin : Set where
  constructor ⟨_,_,_⟩
  field
    h s e : Bool
open Fin public

bit : Fin → Atom → Bool
bit P ends   = h P
bit P stalls = s P
bit P never  = e P

infix 4 _∈_ _∉_ _⊆_ _≐_
_∈_ : Atom → Fin → Set
a ∈ P = T (bit P a)

_∉_ : Atom → Fin → Set
a ∉ P = ¬ (a ∈ P)

_⊆_ : Fin → Fin → Set
P ⊆ N = ∀ a → a ∈ P → a ∈ N

_≐_ : Fin → Fin → Set
P ≐ Q = (P ⊆ Q) × (Q ⊆ P)

⊆-refl : ∀ {P} → P ⊆ P
⊆-refl a m = m

⊆-trans : ∀ {P Q R} → P ⊆ Q → Q ⊆ R → P ⊆ R
⊆-trans p q a m = q a (p a m)

NonEmpty : Fin → Set
NonEmpty P = Σ Atom (λ a → a ∈ P)

-- Two sets share an atom.
Meets : Fin → Fin → Set
Meets P M = Σ Atom (λ a → a ∈ P × a ∈ M)

infixr 7 _∩_
infixr 6 _∪_
_∩_ : Fin → Fin → Fin                -- `lattice::Intersection`: the meet of two needs
⟨ a , b , c ⟩ ∩ ⟨ a′ , b′ , c′ ⟩ = ⟨ a ∧ a′ , b ∧ b′ , c ∧ c′ ⟩

_∪_ : Fin → Fin → Fin                -- `lattice::Union`: the weaker of two givens
⟨ a , b , c ⟩ ∪ ⟨ a′ , b′ , c′ ⟩ = ⟨ a ∨ a′ , b ∨ b′ , c ∨ c′ ⟩

-- The named sets (`execution.rs`).
refused alwaysEnds endsOrStalls neverEnds neverStalls stallsOrEndless alwaysStalls anyEnding : Fin
refused         = ⟨ false , false , false ⟩   -- Refused
alwaysEnds      = ⟨ true  , false , false ⟩   -- AlwaysEnds   {ends}
endsOrStalls    = ⟨ true  , true  , false ⟩   -- EndsOrStalls {ends, stalls}: the need `Ends`
neverEnds       = ⟨ false , false , true  ⟩   -- NeverEnds    {never}
neverStalls     = ⟨ true  , false , true  ⟩   -- NeverStalls  {ends, never}
stallsOrEndless = ⟨ false , true  , true  ⟩   -- StallsOrEndless {stalls, never}
alwaysStalls    = ⟨ false , true  , false ⟩   -- AlwaysStalls {stalls}
anyEnding       = ⟨ true  , true  , true  ⟩   -- AnyEnding    all three

bit-∩ : ∀ P Q a → bit (P ∩ Q) a ≡ (bit P a ∧ bit Q a)
bit-∩ ⟨ _ , _ , _ ⟩ ⟨ _ , _ , _ ⟩ ends   = refl
bit-∩ ⟨ _ , _ , _ ⟩ ⟨ _ , _ , _ ⟩ stalls = refl
bit-∩ ⟨ _ , _ , _ ⟩ ⟨ _ , _ , _ ⟩ never  = refl

bit-∪ : ∀ P Q a → bit (P ∪ Q) a ≡ (bit P a ∨ bit Q a)
bit-∪ ⟨ _ , _ , _ ⟩ ⟨ _ , _ , _ ⟩ ends   = refl
bit-∪ ⟨ _ , _ , _ ⟩ ⟨ _ , _ , _ ⟩ stalls = refl
bit-∪ ⟨ _ , _ , _ ⟩ ⟨ _ , _ , _ ⟩ never  = refl

∈-∩ : ∀ {P Q} a → a ∈ P ∩ Q → a ∈ P × a ∈ Q
∈-∩ {P} {Q} a m = T-∧ (subst T (bit-∩ P Q a) m)

∩-∈ : ∀ {P Q} a → a ∈ P → a ∈ Q → a ∈ P ∩ Q
∩-∈ {P} {Q} a p q = subst T (sym (bit-∩ P Q a)) (∧-T p q)

∈-∪ : ∀ {P Q} a → a ∈ P ∪ Q → a ∈ P ⊎ a ∈ Q
∈-∪ {P} {Q} a m = T-∨ (subst T (bit-∪ P Q a) m)

∪-∈ˡ : ∀ {P Q} a → a ∈ P → a ∈ P ∪ Q
∪-∈ˡ {P} {Q} a p = subst T (sym (bit-∪ P Q a)) (∨-Tˡ p)

∪-∈ʳ : ∀ {P Q} a → a ∈ Q → a ∈ P ∪ Q
∪-∈ʳ {P} {Q} a q = subst T (sym (bit-∪ P Q a)) (∨-Tʳ {bit P a} q)

-- Satisfaction is inclusion; the meet of needs is ∩ and the weaker of givens is ∪, exactly.
meet-exact : ∀ P N₁ N₂ → P ⊆ N₁ ∩ N₂ ⇔ (P ⊆ N₁ × P ⊆ N₂)
meet-exact P N₁ N₂ = (λ p → (λ a m → fst (∈-∩ a (p a m))) , (λ a m → snd (∈-∩ a (p a m))))
           , (λ { (p , q) a m → ∩-∈ a (p a m) (q a m) })

join-exact : ∀ P₁ P₂ N → P₁ ∪ P₂ ⊆ N ⇔ (P₁ ⊆ N × P₂ ⊆ N)
join-exact P₁ P₂ N = (λ p → (λ a m → p a (∪-∈ˡ a m)) , (λ a m → p a (∪-∈ʳ a m)))
           , (λ { (p , q) a m → [ p a , q a ] (∈-∪ a m) })
  where
  [_,_] : {A B C : Set} → (A → C) → (B → C) → A ⊎ B → C
  [ f , g ] (inl a) = f a
  [ f , g ] (inr b) = g b

-- Inclusion as a bit: `lattice::Subset`.
sub? : Fin → Fin → Bool
sub? ⟨ a , b , c ⟩ ⟨ a′ , b′ , c′ ⟩ = (not a ∨ a′) ∧ ((not b ∨ b′) ∧ (not c ∨ c′))

sub?-sound : ∀ P N → T (sub? P N) → P ⊆ N
sub?-sound ⟨ a , b , c ⟩ ⟨ a′ , b′ , c′ ⟩ t ends m   = imp (fst (T-∧ {not a ∨ a′} t)) m
sub?-sound ⟨ a , b , c ⟩ ⟨ a′ , b′ , c′ ⟩ t stalls m = imp (fst (T-∧ {not b ∨ b′} (snd (T-∧ {not a ∨ a′} t)))) m
sub?-sound ⟨ a , b , c ⟩ ⟨ a′ , b′ , c′ ⟩ t never m  = imp (snd (T-∧ {not b ∨ b′} (snd (T-∧ {not a ∨ a′} t)))) m

sub?-complete : ∀ P N → P ⊆ N → T (sub? P N)
sub?-complete ⟨ a , b , c ⟩ ⟨ a′ , b′ , c′ ⟩ p =
  ∧-T (imp-intro (p ends)) (∧-T (imp-intro (p stalls)) (imp-intro (p never)))

-- The sets share an atom, as a bit.
meets? : Fin → Fin → Bool
meets? ⟨ a , b , c ⟩ ⟨ a′ , b′ , c′ ⟩ = (a ∧ a′) ∨ ((b ∧ b′) ∨ (c ∧ c′))

meets?-sound : ∀ P M → T (meets? P M) → Meets P M
meets?-sound ⟨ a , b , c ⟩ ⟨ a′ , b′ , c′ ⟩ t with T-∨ {a ∧ a′} t
... | inl x = ends , T-∧ x
... | inr y with T-∨ {b ∧ b′} y
...   | inl x = stalls , T-∧ x
...   | inr z = never , T-∧ z

meets?-complete : ∀ P M → Meets P M → T (meets? P M)
meets?-complete ⟨ a , b , c ⟩ ⟨ a′ , b′ , c′ ⟩ (ends , p , q)   = ∨-Tˡ (∧-T p q)
meets?-complete ⟨ a , b , c ⟩ ⟨ a′ , b′ , c′ ⟩ (stalls , p , q) = ∨-Tʳ {a ∧ a′} (∨-Tˡ (∧-T p q))
meets?-complete ⟨ a , b , c ⟩ ⟨ a′ , b′ , c′ ⟩ (never , p , q)  = ∨-Tʳ {a ∧ a′} (∨-Tʳ {b ∧ b′} (∧-T p q))

------------------------------------------------------------------------
-- Relations on atoms (`lattice::Rel<FromHalts, FromStalls, FromEndless>`).

record Rel : Set where
  constructor rel
  field
    fromEnds fromStalls fromNever : Fin
open Rel public

at : Rel → Atom → Fin
at R ends   = fromEnds R
at R stalls = fromStalls R
at R never  = fromNever R

-- `lattice::Gate`: the behaviours of F that a bit lets through.
gate : Bool → Fin → Fin
gate g ⟨ a , b , c ⟩ = ⟨ g ∧ a , g ∧ b , g ∧ c ⟩

-- `lattice::Image`, written as Rust writes it.
image : Rel → Fin → Fin
image R P = gate (h P) (at R ends) ∪ (gate (s P) (at R stalls) ∪ gate (e P) (at R never))

-- `lattice::Preimage`, written as Rust writes it: the universal preimage.
pre∀ : Rel → Fin → Fin
pre∀ R N = ⟨ sub? (at R ends) N , sub? (at R stalls) N , sub? (at R never) N ⟩

-- The existential preimage: the input atoms some output of which is in M.
pre∃ : Rel → Fin → Fin
pre∃ R M = ⟨ meets? (at R ends) M , meets? (at R stalls) M , meets? (at R never) M ⟩

bit-gate : ∀ g P a → bit (gate g P) a ≡ (g ∧ bit P a)
bit-gate g ⟨ _ , _ , _ ⟩ ends   = refl
bit-gate g ⟨ _ , _ , _ ⟩ stalls = refl
bit-gate g ⟨ _ , _ , _ ⟩ never  = refl

∈-gate : ∀ g P a → a ∈ gate g P → T g × a ∈ P
∈-gate g P a m = T-∧ (subst T (bit-gate g P a) m)

gate-∈ : ∀ g P a → T g → a ∈ P → a ∈ gate g P
gate-∈ g P a t m = subst T (sym (bit-gate g P a)) (∧-T t m)

-- What membership in each means.
∈-image : ∀ R P b → b ∈ image R P → Σ Atom (λ a → a ∈ P × b ∈ at R a)
∈-image R ⟨ x , y , z ⟩ b m with ∈-∪ {gate x (at R ends)} b m
... | inl g = let (t , q) = ∈-gate x (at R ends) b g in ends , t , q
... | inr m′ with ∈-∪ {gate y (at R stalls)} b m′
...   | inl g = let (t , q) = ∈-gate y (at R stalls) b g in stalls , t , q
...   | inr g = let (t , q) = ∈-gate z (at R never) b g in never , t , q

image-∈ : ∀ R P a b → a ∈ P → b ∈ at R a → b ∈ image R P
image-∈ R ⟨ x , y , z ⟩ ends b p q =
  ∪-∈ˡ {gate x (at R ends)} b (gate-∈ x (at R ends) b p q)
image-∈ R ⟨ x , y , z ⟩ stalls b p q =
  ∪-∈ʳ {gate x (at R ends)} b (∪-∈ˡ {gate y (at R stalls)} b (gate-∈ y (at R stalls) b p q))
image-∈ R ⟨ x , y , z ⟩ never b p q =
  ∪-∈ʳ {gate x (at R ends)} b (∪-∈ʳ {gate y (at R stalls)} b (gate-∈ z (at R never) b p q))

bit-pre∀ : ∀ R N a → bit (pre∀ R N) a ≡ sub? (at R a) N
bit-pre∀ R N ends   = refl
bit-pre∀ R N stalls = refl
bit-pre∀ R N never  = refl

∈-pre∀ : ∀ R N a → a ∈ pre∀ R N → at R a ⊆ N
∈-pre∀ R N a m = sub?-sound (at R a) N (subst T (bit-pre∀ R N a) m)

pre∀-∈ : ∀ R N a → at R a ⊆ N → a ∈ pre∀ R N
pre∀-∈ R N a p = subst T (sym (bit-pre∀ R N a)) (sub?-complete (at R a) N p)

bit-pre∃ : ∀ R M a → bit (pre∃ R M) a ≡ meets? (at R a) M
bit-pre∃ R M ends   = refl
bit-pre∃ R M stalls = refl
bit-pre∃ R M never  = refl

∈-pre∃ : ∀ R M a → a ∈ pre∃ R M → Meets (at R a) M
∈-pre∃ R M a m = meets?-sound (at R a) M (subst T (bit-pre∃ R M a) m)

pre∃-∈ : ∀ R M a → Meets (at R a) M → a ∈ pre∃ R M
pre∃-∈ R M a p = subst T (sym (bit-pre∃ R M a)) (meets?-complete (at R a) M p)

------------------------------------------------------------------------
-- THE GALOIS CONNECTION, for every relation.

galois : ∀ R P N → image R P ⊆ N ⇔ P ⊆ pre∀ R N
galois R P N =
    (λ i a m → pre∀-∈ R N a (λ b q → i b (image-∈ R P a b m q)))
  , (λ p b m → let (a , pa , q) = ∈-image R P b m in ∈-pre∀ R N a (p a pa) b q)

-- Monotone, both.
image-mono : ∀ R {P Q} → P ⊆ Q → image R P ⊆ image R Q
image-mono R {P} {Q} pq b m = let (a , pa , q) = ∈-image R P b m in image-∈ R Q a b (pq a pa) q

pre∀-mono : ∀ R {N M} → N ⊆ M → pre∀ R N ⊆ pre∀ R M
pre∀-mono R {N} {M} nm a m = pre∀-∈ R M a (⊆-trans (∈-pre∀ R N a m) nm)

-- The existential preimage: transposition of "shares an atom".
transpose∃ : ∀ R P M → Meets (image R P) M ⇔ Meets P (pre∃ R M)
transpose∃ R P M =
    (λ { (b , bi , bm) → let (a , pa , q) = ∈-image R P b bi in a , pa , pre∃-∈ R M a (b , q , bm) })
  , (λ { (a , pa , am) → let (b , q , bm) = ∈-pre∃ R M a am in b , image-∈ R P a b pa q , bm })

-- The converse relation: b ∈ conv R c  ⇔  c ∈ R b.
conv : Rel → Rel
conv R = rel (col ends) (col stalls) (col never)
  where
  col : Atom → Fin
  col c = ⟨ bit (at R ends) c , bit (at R stalls) c , bit (at R never) c ⟩

conv-∈ : ∀ R b c → c ∈ at R b → b ∈ at (conv R) c
conv-∈ R ends   ends   m = m
conv-∈ R ends   stalls m = m
conv-∈ R ends   never  m = m
conv-∈ R stalls ends   m = m
conv-∈ R stalls stalls m = m
conv-∈ R stalls never  m = m
conv-∈ R never  ends   m = m
conv-∈ R never  stalls m = m
conv-∈ R never  never  m = m

∈-conv : ∀ R b c → b ∈ at (conv R) c → c ∈ at R b
∈-conv R ends   ends   m = m
∈-conv R ends   stalls m = m
∈-conv R ends   never  m = m
∈-conv R stalls ends   m = m
∈-conv R stalls stalls m = m
∈-conv R stalls never  m = m
∈-conv R never  ends   m = m
∈-conv R never  stalls m = m
∈-conv R never  never  m = m

pre∃-is-conv-image : ∀ R M → pre∃ R M ≐ image (conv R) M
pre∃-is-conv-image R M =
    (λ a m → let (c , q , cm) = ∈-pre∃ R M a m in image-∈ (conv R) M c a cm (conv-∈ R a c q))
  , (λ a m → let (c , cm , q) = ∈-image (conv R) M a m in pre∃-∈ R M a (c , ∈-conv R a c q , cm))

-- So pre∃ R is a left adjoint: of the universal preimage along the converse.
pre∃-galois : ∀ R M X → pre∃ R M ⊆ X ⇔ M ⊆ pre∀ (conv R) X
pre∃-galois R M X =
    (λ p → fst (galois (conv R) M X) (⊆-trans (snd (pre∃-is-conv-image R M)) p))
  , (λ q → ⊆-trans (fst (pre∃-is-conv-image R M)) (snd (galois (conv R) M X) q))

------------------------------------------------------------------------
-- Composition (`machines::After<A, B>`): first R, then S.

infixr 9 _⨾_
_⨾_ : Rel → Rel → Rel
R ⨾ S = rel (image S (at R ends)) (image S (at R stalls)) (image S (at R never))

at-⨾ : ∀ R S a → at (R ⨾ S) a ≡ image S (at R a)
at-⨾ R S ends   = refl
at-⨾ R S stalls = refl
at-⨾ R S never  = refl

image-⨾ : ∀ R S P → image (R ⨾ S) P ≐ image S (image R P)
image-⨾ R S P =
    (λ c m → let (a , pa , q) = ∈-image (R ⨾ S) P c m
                 (b , rb , sc) = ∈-image S (at R a) c (subst (c ∈_) (at-⨾ R S a) q)
             in image-∈ S (image R P) b c (image-∈ R P a b pa rb) sc)
  , (λ c m → let (b , bi , sc) = ∈-image S (image R P) c m
                 (a , pa , rb) = ∈-image R P b bi
             in image-∈ (R ⨾ S) P a c pa (subst (c ∈_) (sym (at-⨾ R S a)) (image-∈ S (at R a) b c rb sc)))

pre∀-⨾ : ∀ R S N → pre∀ (R ⨾ S) N ≐ pre∀ R (pre∀ S N)
pre∀-⨾ R S N =
    (λ a m → pre∀-∈ R (pre∀ S N) a (λ b rb → pre∀-∈ S N b (λ c sc →
               ∈-pre∀ (R ⨾ S) N a m c (subst (c ∈_) (sym (at-⨾ R S a)) (image-∈ S (at R a) b c rb sc)))))
  , (λ a m → pre∀-∈ (R ⨾ S) N a (λ c q →
               let (b , rb , sc) = ∈-image S (at R a) c (subst (c ∈_) (at-⨾ R S a) q)
               in ∈-pre∀ S N b (∈-pre∀ R (pre∀ S N) a m b rb) c sc))

pre∃-⨾ : ∀ R S M → pre∃ (R ⨾ S) M ≐ pre∃ R (pre∃ S M)
pre∃-⨾ R S M =
    (λ a m → let (c , q , cm) = ∈-pre∃ (R ⨾ S) M a m
                 (b , rb , sc) = ∈-image S (at R a) c (subst (c ∈_) (at-⨾ R S a) q)
             in pre∃-∈ R (pre∃ S M) a (b , rb , pre∃-∈ S M b (c , sc , cm)))
  , (λ a m → let (b , rb , bm) = ∈-pre∃ R (pre∃ S M) a m
                 (c , sc , cm) = ∈-pre∃ S M b bm
             in pre∃-∈ (R ⨾ S) M a (c , subst (c ∈_) (sym (at-⨾ R S a)) (image-∈ S (at R a) b c rb sc) , cm))

------------------------------------------------------------------------
-- What adjoints keep.

pre∀-∩ : ∀ R N₁ N₂ → pre∀ R (N₁ ∩ N₂) ≐ pre∀ R N₁ ∩ pre∀ R N₂
pre∀-∩ R N₁ N₂ =
    (λ a m → let p = ∈-pre∀ R (N₁ ∩ N₂) a m in
             ∩-∈ a (pre∀-∈ R N₁ a (λ b q → fst (∈-∩ b (p b q)))) (pre∀-∈ R N₂ a (λ b q → snd (∈-∩ b (p b q)))))
  , (λ a m → let (m₁ , m₂) = ∈-∩ {pre∀ R N₁} a m in
             pre∀-∈ R (N₁ ∩ N₂) a (λ b q → ∩-∈ b (∈-pre∀ R N₁ a m₁ b q) (∈-pre∀ R N₂ a m₂ b q)))

image-∪ : ∀ R P₁ P₂ → image R (P₁ ∪ P₂) ≐ image R P₁ ∪ image R P₂
image-∪ R P₁ P₂ =
    (λ b m → let (a , pa , q) = ∈-image R (P₁ ∪ P₂) b m in
             case (∈-∪ {P₁} a pa) (λ p → ∪-∈ˡ {image R P₁} b (image-∈ R P₁ a b p q))
                                  (λ p → ∪-∈ʳ {image R P₁} b (image-∈ R P₂ a b p q)))
  , (λ b m → case (∈-∪ {image R P₁} b m)
                  (λ i → let (a , pa , q) = ∈-image R P₁ b i in image-∈ R (P₁ ∪ P₂) a b (∪-∈ˡ {P₁} a pa) q)
                  (λ i → let (a , pa , q) = ∈-image R P₂ b i in image-∈ R (P₁ ∪ P₂) a b (∪-∈ʳ {P₁} a pa) q))
  where
  case : {A B C : Set} → A ⊎ B → (A → C) → (B → C) → C
  case (inl a) f g = f a
  case (inr b) f g = g b

pre∃-∪ : ∀ R M₁ M₂ → pre∃ R (M₁ ∪ M₂) ≐ pre∃ R M₁ ∪ pre∃ R M₂
pre∃-∪ R M₁ M₂ =
    (λ a m → let (c , q , cm) = ∈-pre∃ R (M₁ ∪ M₂) a m in
             case (∈-∪ {M₁} c cm) (λ p → ∪-∈ˡ {pre∃ R M₁} a (pre∃-∈ R M₁ a (c , q , p)))
                                  (λ p → ∪-∈ʳ {pre∃ R M₁} a (pre∃-∈ R M₂ a (c , q , p))))
  , (λ a m → case (∈-∪ {pre∃ R M₁} a m)
                  (λ i → let (c , q , cm) = ∈-pre∃ R M₁ a i in pre∃-∈ R (M₁ ∪ M₂) a (c , q , ∪-∈ˡ {M₁} c cm))
                  (λ i → let (c , q , cm) = ∈-pre∃ R M₂ a i in pre∃-∈ R (M₁ ∪ M₂) a (c , q , ∪-∈ʳ {M₁} c cm)))
  where
  case : {A B C : Set} → A ⊎ B → (A → C) → (B → C) → C
  case (inl a) f g = f a
  case (inr b) f g = g b

------------------------------------------------------------------------
-- `machines::Both<A, B>`: two machines read side by side give either's behaviours (its
-- finiteness clause is `Union` of the images, its need `Intersection` of the pullbacks).
-- That is the relation R ⊔ S, so it is a Galois pair by `galois`.

infixr 6 _⊔ᴿ_
_⊔ᴿ_ : Rel → Rel → Rel
R ⊔ᴿ S = rel (fromEnds R ∪ fromEnds S) (fromStalls R ∪ fromStalls S) (fromNever R ∪ fromNever S)

at-⊔ : ∀ R S a → at (R ⊔ᴿ S) a ≡ at R a ∪ at S a
at-⊔ R S ends   = refl
at-⊔ R S stalls = refl
at-⊔ R S never  = refl

both-image : ∀ R S P → image (R ⊔ᴿ S) P ≐ image R P ∪ image S P
both-image R S P =
    (λ b m → let (a , pa , q) = ∈-image (R ⊔ᴿ S) P b m in
             case (∈-∪ {at R a} b (subst (b ∈_) (at-⊔ R S a) q))
                  (λ r → ∪-∈ˡ {image R P} b (image-∈ R P a b pa r))
                  (λ r → ∪-∈ʳ {image R P} b (image-∈ S P a b pa r)))
  , (λ b m → case (∈-∪ {image R P} b m)
                  (λ i → let (a , pa , q) = ∈-image R P b i in
                         image-∈ (R ⊔ᴿ S) P a b pa (subst (b ∈_) (sym (at-⊔ R S a)) (∪-∈ˡ {at R a} b q)))
                  (λ i → let (a , pa , q) = ∈-image S P b i in
                         image-∈ (R ⊔ᴿ S) P a b pa (subst (b ∈_) (sym (at-⊔ R S a)) (∪-∈ʳ {at R a} b q))))
  where
  case : {A B C : Set} → A ⊎ B → (A → C) → (B → C) → C
  case (inl a) f g = f a
  case (inr b) f g = g b

both-pre∀ : ∀ R S N → pre∀ (R ⊔ᴿ S) N ≐ pre∀ R N ∩ pre∀ S N
both-pre∀ R S N =
    (λ a m → let p = ∈-pre∀ (R ⊔ᴿ S) N a m in
             ∩-∈ a (pre∀-∈ R N a (λ b q → p b (subst (b ∈_) (sym (at-⊔ R S a)) (∪-∈ˡ {at R a} b q))))
                   (pre∀-∈ S N a (λ b q → p b (subst (b ∈_) (sym (at-⊔ R S a)) (∪-∈ʳ {at R a} b q)))))
  , (λ a m → let (mr , ms) = ∈-∩ {pre∀ R N} a m in
             pre∀-∈ (R ⊔ᴿ S) N a (λ b q →
               case (∈-∪ {at R a} b (subst (b ∈_) (at-⊔ R S a) q))
                    (∈-pre∀ R N a mr b) (∈-pre∀ S N a ms b)))
  where
  case : {A B C : Set} → A ⊎ B → (A → C) → (B → C) → C
  case (inl a) f g = f a
  case (inr b) f g = g b

-- The law `Both` states: G ⊨ RA N ∩ RB N  ⇔  PA G ∪ PB G ⊨ N.
both-galois : ∀ R S P N → (image R P ∪ image S P ⊆ N) ⇔ (P ⊆ pre∀ R N ∩ pre∀ S N)
both-galois R S P N =
    (λ i → snd (meet-exact P (pre∀ R N) (pre∀ S N))
                 (fst (galois R P N) (fst (fst (join-exact (image R P) (image S P) N) i)) ,
                  fst (galois S P N) (snd (fst (join-exact (image R P) (image S P) N) i))))
  , (λ p → snd (join-exact (image R P) (image S P) N)
                 (snd (galois R P N) (fst (fst (meet-exact P (pre∀ R N) (pre∀ S N)) p)) ,
                  snd (galois S P N) (snd (fst (meet-exact P (pre∀ R N) (pre∀ S N)) p))))

-- `then`, and a fold (a machine, then a reader to the end), ask two plain meets of the
-- input: the machine's own need, and the next need pulled back. Exactly right.
then-need : ∀ R want P N → P ⊆ want ∩ pre∀ R N ⇔ (P ⊆ want × image R P ⊆ N)
then-need R want P N =
    (λ p → fst (fst (meet-exact P want (pre∀ R N)) p) , snd (galois R P N) (snd (fst (meet-exact P want (pre∀ R N)) p)))
  , (λ { (p , i) → snd (meet-exact P want (pre∀ R N)) (p , fst (galois R P N) i) })

------------------------------------------------------------------------
-- The relations of `execution.rs`, as written there (`lattice::Taking`, ...).

taking filtering stopping cycling keeping : Rel
taking    = rel alwaysEnds endsOrStalls alwaysEnds        -- Taking
filtering = rel alwaysEnds alwaysStalls stallsOrEndless   -- Filtering
stopping  = rel alwaysEnds endsOrStalls endsOrStalls      -- Stopping
cycling   = rel neverStalls alwaysStalls neverEnds        -- Cycling
keeping   = rel alwaysEnds alwaysStalls neverEnds         -- Keeping

-- The binary images, as written there (`lattice::Chained`, `Zipped`, `Merged`, `Flattened`).
chainedF zippedF mergedF flattenedF : Fin → Fin → Fin
chainedF ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ = ⟨ h₁ ∧ h₂ , s₁ ∨ (h₁ ∧ s₂) , e₁ ∨ (h₁ ∧ e₂) ⟩
zippedF  ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ = ⟨ h₁ ∨ h₂ , s₁ ∨ s₂ , e₁ ∧ e₂ ⟩
mergedF  ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ = ⟨ h₁ ∧ h₂ , s₁ ∨ s₂ , (e₁ ∧ (h₂ ∨ e₂)) ∨ (e₂ ∧ h₁) ⟩
flattenedF ⟨ h₁ , s₁ , e₁ ⟩ ⟨ h₂ , s₂ , e₂ ⟩ = ⟨ h₁ , s₁ ∨ (s₂ ∨ (e₁ ∧ h₂)) , e₂ ∨ (e₁ ∧ h₂) ⟩

-- `execution::Joined`: Image<Filtering, Merged<F1, F2>>.
joinedF : Fin → Fin → Fin
joinedF P Q = image filtering (mergedF P Q)

-- The assertions of `execution.rs`'s test `a_need_of_never_ends_is_met_only_by_never_ends`,
-- by computation.
rust-∩₁ : anyEnding ∩ endsOrStalls ≡ endsOrStalls
rust-∩₁ = refl
rust-∩₂ : neverEnds ∩ alwaysEnds ≡ refused
rust-∩₂ = refl
rust-∩₃ : neverEnds ∩ anyEnding ≡ neverEnds
rust-∩₃ = refl
rust-∪₁ : alwaysEnds ∪ neverEnds ≡ neverStalls
rust-∪₁ = refl
rust-pre-taking : pre∀ taking endsOrStalls ≡ anyEnding
rust-pre-taking = refl
rust-pre-filtering : pre∀ filtering endsOrStalls ≡ endsOrStalls
rust-pre-filtering = refl
rust-pre-stopping : pre∀ stopping endsOrStalls ≡ anyEnding
rust-pre-stopping = refl
rust-img-filtering : image filtering neverEnds ≡ stallsOrEndless
rust-img-filtering = refl
rust-img-stopping : image stopping neverEnds ≡ endsOrStalls
rust-img-stopping = refl
rust-pre-stopping-server : pre∀ stopping neverEnds ≡ refused
rust-pre-stopping-server = refl
rust-img-taking : image taking anyEnding ≡ endsOrStalls
rust-img-taking = refl
rust-img-cycling : image cycling alwaysEnds ≡ neverStalls
rust-img-cycling = refl
rust-zip : zippedF alwaysEnds neverEnds ≡ alwaysEnds
rust-zip = refl
rust-merge : mergedF alwaysEnds neverEnds ≡ neverEnds
rust-merge = refl
rust-chain : chainedF neverEnds alwaysEnds ≡ neverEnds
rust-chain = refl
rust-flat : flattenedF neverEnds alwaysEnds ≡ stallsOrEndless
rust-flat = refl
-- `machines::both_is_the_meet_of_two_morphisms`: Both<Takes, Keeps> over NeverEnds.
rust-both : image (taking ⊔ᴿ keeping) neverEnds ≡ neverStalls
rust-both = refl
-- `std_iters`: zip with a stream that ends is take, both ways, for every non-empty set.
rust-zip-is-take : ∀ P → NonEmpty P → zippedF alwaysEnds P ≐ image taking P × zippedF P alwaysEnds ≐ image taking P
rust-zip-is-take ⟨ true  , s , e ⟩ _ = ≐-of (zipL s e) , ≐-of (zipR s e)
  where
  ≐-of : ∀ {P Q} → P ≡ Q → P ≐ Q
  ≐-of refl = ⊆-refl , ⊆-refl
  zipL : ∀ s e → zippedF alwaysEnds ⟨ true , s , e ⟩ ≡ image taking ⟨ true , s , e ⟩
  zipL true  true  = refl
  zipL true  false = refl
  zipL false true  = refl
  zipL false false = refl
  zipR : ∀ s e → zippedF ⟨ true , s , e ⟩ alwaysEnds ≡ image taking ⟨ true , s , e ⟩
  zipR true  true  = refl
  zipR true  false = refl
  zipR false true  = refl
  zipR false false = refl
rust-zip-is-take ⟨ false , true , e ⟩ _ = ≐-of (zipL e) , ≐-of (zipR e)
  where
  ≐-of : ∀ {P Q} → P ≡ Q → P ≐ Q
  ≐-of refl = ⊆-refl , ⊆-refl
  zipL : ∀ e → zippedF alwaysEnds ⟨ false , true , e ⟩ ≡ image taking ⟨ false , true , e ⟩
  zipL true  = refl
  zipL false = refl
  zipR : ∀ e → zippedF ⟨ false , true , e ⟩ alwaysEnds ≡ image taking ⟨ false , true , e ⟩
  zipR true  = refl
  zipR false = refl
rust-zip-is-take ⟨ false , false , true ⟩ _ = (⊆-refl , ⊆-refl) , (⊆-refl , ⊆-refl)
rust-zip-is-take ⟨ false , false , false ⟩ (ends , ())
rust-zip-is-take ⟨ false , false , false ⟩ (stalls , ())
rust-zip-is-take ⟨ false , false , false ⟩ (never , ())

------------------------------------------------------------------------
-- THE EXIT CLAUSE: two bits given, three needed (`execution::Exits`).

record Given : Set where
  constructor given
  field
    trunc whole : Bool          -- `Truncatable`, `Whole`
open Given public

record Need : Set where
  constructor need
  field
    needsTrunc needsWhole refuses : Bool   -- `NeedsTruncatable`, `NeedsWhole`, `Refuses`
open Need public

-- `ExitMetBy`: not refused, and every bit required is given.
SatE : Given → Need → Set
SatE g n = ¬ T (refuses n) × (T (needsTrunc n) → T (trunc g)) × (T (needsWhole n) → T (whole g))

-- Named values, given (`exits!`).
canExitEarlyG mustFinishG prefixG anyExitG : Given
canExitEarlyG = given true  true     -- CanExitEarly
mustFinishG   = given false true     -- MustFinish
prefixG       = given true  false    -- Prefix (to be SoFar)
anyExitG      = given false false    -- AnyExit

-- Named values, needed.
anyExitN mustFinishN canExitEarlyN everyPrefixN refusedN : Need
anyExitN      = need false false false
mustFinishN   = need false true  false
canExitEarlyN = need true  false false
everyPrefixN  = need true  true  false
refusedN      = need true  true  true

-- `lattice::ExitStricter`: what either requires.
needMeet : Need → Need → Need
needMeet n₁ n₂ = need (needsTrunc n₁ ∨ needsTrunc n₂) (needsWhole n₁ ∨ needsWhole n₂) (refuses n₁ ∨ refuses n₂)

-- `lattice::ExitAnd`: the bits both give.
givenAnd : Given → Given → Given
givenAnd g₁ g₂ = given (trunc g₁ ∧ trunc g₂) (whole g₁ ∧ whole g₂)

needMeet-exact : ∀ g n₁ n₂ → SatE g (needMeet n₁ n₂) ⇔ (SatE g n₁ × SatE g n₂)
needMeet-exact g n₁ n₂ =
    (λ { (x , t , w) →
         ((λ r → x (∨-Tˡ r)) , (λ q → t (∨-Tˡ q)) , (λ q → w (∨-Tˡ q)))
       , ((λ r → x (∨-Tʳ {refuses n₁} r)) , (λ q → t (∨-Tʳ {needsTrunc n₁} q)) , (λ q → w (∨-Tʳ {needsWhole n₁} q))) })
  , (λ { ((x₁ , t₁ , w₁) , (x₂ , t₂ , w₂)) →
         (λ r → either (T-∨ {refuses n₁} r) x₁ x₂)
       , (λ q → either (T-∨ {needsTrunc n₁} q) t₁ t₂)
       , (λ q → either (T-∨ {needsWhole n₁} q) w₁ w₂) })
  where
  either : {A B C : Set} → A ⊎ B → (A → C) → (B → C) → C
  either (inl a) f g = f a
  either (inr b) f g = g b

givenAnd-exact : ∀ g₁ g₂ n → SatE (givenAnd g₁ g₂) n ⇔ (SatE g₁ n × SatE g₂ n)
givenAnd-exact g₁ g₂ n =
    (λ { (x , t , w) → (x , (λ q → fst (T-∧ (t q))) , (λ q → fst (T-∧ (w q))))
                     , (x , (λ q → snd (T-∧ {trunc g₁} (t q))) , (λ q → snd (T-∧ {whole g₁} (w q)))) })
  , (λ { ((x , t₁ , w₁) , (_ , t₂ , w₂)) → x , (λ q → ∧-T (t₁ q) (t₂ q)) , (λ q → ∧-T (w₁ q) (w₂ q)) })

-- `lattice::Folded` and `lattice::Unfolded`: a fold's yields, and their pullback.
folded : Given → Given
folded g = given false (whole g)

unfolded : Need → Need
unfolded n = need false (needsWhole n) (refuses n ∨ needsTrunc n)

folded-galois : ∀ g n → SatE (folded g) n ⇔ SatE g (unfolded n)
folded-galois g n =
    (λ { (x , t , w) → (λ r → either (T-∨ {refuses n} r) x (λ q → t q)) , (λ ()) , w })
  , (λ { (x , _ , w) → (λ r → x (∨-Tˡ r)) , (λ q → ⊥-elim (x (∨-Tʳ {refuses n} q))) , w })
  where
  either : {A B C : Set} → A ⊎ B → (A → C) → (B → C) → C
  either (inl a) f g = f a
  either (inr b) f g = g b
  ⊥-elim : {A : Set} → ⊥ → A
  ⊥-elim ()

-- `lattice::Parted`: a part cut where a stop fell in no order; and its pullback, which Rust
-- does not need (nothing reads back through a cut).
parted : Given → Given
parted g = given (trunc g) false

unparted : Need → Need
unparted n = need (needsTrunc n) false (refuses n ∨ needsWhole n)

parted-galois : ∀ g n → SatE (parted g) n ⇔ SatE g (unparted n)
parted-galois g n =
    (λ { (x , t , w) → (λ r → either (T-∨ {refuses n} r) x (λ q → w q)) , t , (λ ()) })
  , (λ { (x , t , _) → (λ r → x (∨-Tˡ r)) , t , (λ q → ⊥-elim (x (∨-Tʳ {refuses n} q))) })
  where
  either : {A B C : Set} → A ⊎ B → (A → C) → (B → C) → C
  either (inl a) f g = f a
  either (inr b) f g = g b
  ⊥-elim : {A : Set} → ⊥ → A
  ⊥-elim ()

-- The assertions of `execution.rs`'s test `the_exit_clause_is_two_bits`, by computation.
rust-exit₁ : needMeet mustFinishN canExitEarlyN ≡ everyPrefixN
rust-exit₁ = refl
rust-exit₂ : needMeet anyExitN canExitEarlyN ≡ canExitEarlyN
rust-exit₂ = refl
rust-exit₃ : refuses (needMeet refusedN anyExitN) ≡ true          -- Refused
rust-exit₃ = refl
rust-exit₄ : givenAnd canExitEarlyG prefixG ≡ prefixG
rust-exit₄ = refl
rust-exit₅ : givenAnd mustFinishG prefixG ≡ anyExitG
rust-exit₅ = refl
rust-exit₆ : folded canExitEarlyG ≡ mustFinishG
rust-exit₆ = refl
rust-exit₇ : folded prefixG ≡ anyExitG
rust-exit₇ = refl
rust-exit₈ : refuses (unfolded canExitEarlyN) ≡ true               -- Refused
rust-exit₈ = refl
rust-exit₉ : unfolded mustFinishN ≡ mustFinishN
rust-exit₉ = refl
rust-exit₁₀ : parted canExitEarlyG ≡ prefixG
rust-exit₁₀ = refl
-- And the meets the test makes: EveryPrefix ⊨ CanExitEarly given, MustFinish need by
-- CanExitEarly, a Prefix read by CanExitEarly, AnyExit by AnyExit; a Prefix refused by
-- MustFinish, a MustFinish refused by CanExitEarly, Refused met by nothing.
rust-exit-meets : SatE canExitEarlyG everyPrefixN × SatE canExitEarlyG mustFinishN × SatE mustFinishG mustFinishN
                × SatE prefixG canExitEarlyN × SatE anyExitG anyExitN
rust-exit-meets = ((λ ()) , (λ _ → tt) , (λ _ → tt)) , ((λ ()) , (λ ()) , (λ _ → tt)) , ((λ ()) , (λ ()) , (λ _ → tt))
                , ((λ ()) , (λ _ → tt) , (λ ())) , ((λ ()) , (λ ()) , (λ ()))

rust-exit-refuses : ¬ SatE prefixG mustFinishN × ¬ SatE mustFinishG canExitEarlyN × (∀ g → ¬ SatE g refusedN)
rust-exit-refuses = (λ { (_ , _ , w) → w tt }) , (λ { (_ , t , _) → t tt }) , (λ g → λ { (x , _ , _) → x tt })

-- `execution::Ends` = (EndsOrStalls, MustFinish), and `MeetsEnds` is "no Endless bit, and
-- the Whole bit": the same bound.
meets-ends : ∀ P g → (P ⊆ endsOrStalls × SatE g mustFinishN) ⇔ (never ∉ P × T (whole g))
meets-ends P g =
    (λ { (p , (_ , _ , w)) → (λ m → p never m) , w tt })
  , (λ { (n , w) → (λ { ends m → tt ; stalls m → tt ; never m → ⊥-elim (n m) }) , ((λ ()) , (λ ()) , (λ _ → w)) })
  where
  ⊥-elim : {A : Set} → ⊥ → A
  ⊥-elim ()
