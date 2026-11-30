{-# OPTIONS --without-K --safe #-}

-- What the one push module rests on, beyond Push.agda / Yoneda.agda / YonedaAlg.agda.
-- Values only: no borrows, no linearity. Builtins only.
--
--   1. A sink that may refuse (TryMutatedBy): feeding is an action of lists that
--      stops at the first refusal                               feed-++
--   2. A transducer (a machine whose step gives a list, with a flush at the end)
--      acts on sources (`through`) and on sinks (`pull`), and feeding cannot tell
--      which side it was put on; the flush happens once          through-is-pull
--   3. Both actions are functorial                    through-id pull-id through-then
--   4. A pure arrow is exactly a machine with no state           pure-is-stateless
--   5. With steps that may stop, the fan-out's yield is These    these-β₁ these-β₂ these-η

module PushFeed where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)

infixr 5 _++_
infixr 2 _×_
infixr 1 _⊎_

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

data _⊎_ (A B : Set) : Set where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

_++_ : {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

++-assoc : {A : Set} (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc []       ys zs = refl
++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

-- the result of feeding: refused with E, or the new state
_>>=_ : {E A B : Set} → E ⊎ A → (A → E ⊎ B) → E ⊎ B
inj₁ e >>= f = inj₁ e
inj₂ a >>= f = f a

mapR : {E A B : Set} → (A → B) → E ⊎ A → E ⊎ B
mapR f (inj₁ e) = inj₁ e
mapR f (inj₂ a) = inj₂ (f a)

-- ---------------------------------------------------------------------------
-- 1. Sinks that may refuse.

module Sink {E O : Set} where

  -- TryMutatedBy: a state M with a step that eats or refuses
  Step : Set → Set
  Step M = M → O → E ⊎ M

  -- the one entry point: feed a source (here, its list of items) into a held sink
  feed : {M : Set} → Step M → M → List O → E ⊎ M
  feed k m []       = inj₂ m
  feed k m (o ∷ os) = k m o >>= λ m′ → feed k m′ os

  -- THEOREM. Feeding one source after another is feeding their chain, and a refusal
  -- in the first stops the second.
  feed-++ : {M : Set} (k : Step M) (m : M) (xs ys : List O)
          → feed k m (xs ++ ys) ≡ (feed k m xs >>= λ m′ → feed k m′ ys)
  feed-++ k m []       ys = refl
  feed-++ k m (x ∷ xs) ys with k m x
  ... | inj₁ e  = refl
  ... | inj₂ m′ = feed-++ k m′ xs ys

-- ---------------------------------------------------------------------------
-- 2. A transducer between a source and a sink.

module Transducer {E I O S : Set} where
  open Sink {E}

  -- a machine stepped in a state S, giving a list per item (Push.agda: a push
  -- piece IS this), and what it still holds when the input ends
  record Trans : Set where
    field
      step  : S → I → S × List O
      flush : S → List O
  open Trans

  -- pushed forward along a source: everything it gives, then the flush
  through : Trans → S → List I → List O
  through t s []       = flush t s
  through t s (i ∷ is) = snd (step t s i) ++ through t (fst (step t s i)) is

  -- pulled back along a sink: a sink for the transducer's input
  pull : {M : Set} → Trans → Step {O} M → Step {I} (S × M)
  pull t k (s , m) i = mapR (fst (step t s i) ,_) (feed k m (snd (step t s i)))

  -- ending the pulled-back sink: flush into the inner sink, once
  finish : {M : Set} → Trans → Step {O} M → S × M → E ⊎ M
  finish t k (s , m) = feed k m (flush t s)

  lemma : {M : Set} (t : Trans) (k : Step {O} M) (s′ : S) (is : List I) (r : E ⊎ M)
        → ((m′ : M) → feed k m′ (through t s′ is)
                     ≡ (feed (pull t k) (s′ , m′) is >>= finish t k))
        → (r >>= λ m′ → feed k m′ (through t s′ is))
        ≡ ((mapR (s′ ,_) r >>= λ p → feed (pull t k) p is) >>= finish t k)
  lemma t k s′ is (inj₁ e)  ih = refl
  lemma t k s′ is (inj₂ m′) ih = ih m′

  -- THEOREM (the law of the push module). Feeding the transduced source into the
  -- sink is feeding the source into the transduced sink and then finishing it:
  -- same final state, or the same refusal. The flush is fed exactly once, and only
  -- if nothing was refused before it.
  through-is-pull : {M : Set} (t : Trans) (k : Step {O} M) (s : S) (m : M) (is : List I)
                  → feed k m (through t s is)
                  ≡ (feed (pull t k) (s , m) is >>= finish t k)
  through-is-pull t k s m []       = refl
  through-is-pull t k s m (i ∷ is) =
    trans (feed-++ k m (snd (step t s i)) (through t (fst (step t s i)) is))
          (lemma t k (fst (step t s i)) is (feed k m (snd (step t s i)))
                 (λ m′ → through-is-pull t k (fst (step t s i)) m′ is))

-- ---------------------------------------------------------------------------
-- 3. Functoriality: the identity transducer, and one after another.

module Functor where
  open Sink
  open Transducer
  open Trans

  idT : {E A : Set} → Trans {E} {A} {A} {⊤}
  idT = record { step = λ _ a → tt , a ∷ [] ; flush = λ _ → [] }

  ++-[] : {A : Set} (xs : List A) → xs ++ [] ≡ xs
  ++-[] []       = refl
  ++-[] (x ∷ xs) = cong (x ∷_) (++-[] xs)

  -- THEOREM. The identity transducer changes no source ...
  through-id : {E A : Set} (xs : List A) → through {E} idT tt xs ≡ xs
  through-id []       = refl
  through-id (x ∷ xs) = cong (x ∷_) (through-id xs)

  -- ... and no sink.
  pull-id : {E A M : Set} (k : Step {E} {A} M) (m : M) (a : A)
          → pull idT k (tt , m) a ≡ mapR (tt ,_) (k m a)
  pull-id k m a with k m a
  ... | inj₁ e  = refl
  ... | inj₂ m′ = refl

  -- a transducer run over a list, without its flush: the state after, and what it gave
  runT : {E B C T : Set} → Trans {E} {B} {C} {T} → T → List B → T × List C
  runT u q []       = q , []
  runT u q (b ∷ bs) = fst (runT u (fst (step u q b)) bs)
                    , snd (step u q b) ++ snd (runT u (fst (step u q b)) bs)

  -- one transducer after another: the second is stepped on what the first gives,
  -- and at the end the first's flush goes through the second before the second's own
  thenT : {E A B C S T : Set} → Trans {E} {A} {B} {S} → Trans {E} {B} {C} {T}
        → Trans {E} {A} {C} {S × T}
  thenT t u = record
    { step  = λ { (s , q) a → (fst (step t s a) , fst (runT u q (snd (step t s a))))
                            , snd (runT u q (snd (step t s a))) }
    ; flush = λ { (s , q) → through u q (flush t s) }
    }

  through-++ : {E B C T : Set} (u : Trans {E} {B} {C} {T}) (q : T) (xs ys : List B)
             → through u q (xs ++ ys)
             ≡ snd (runT u q xs) ++ through u (fst (runT u q xs)) ys
  through-++ u q []       ys = refl
  through-++ u q (x ∷ xs) ys =
    trans (cong (snd (step u q x) ++_) (through-++ u (fst (step u q x)) xs ys))
          (sym (++-assoc (snd (step u q x)) (snd (runT u (fst (step u q x)) xs)) _))

  -- THEOREM. Through one transducer and then another is through the two composed:
  -- `through` is a functor from transducers to maps of sources. With
  -- `through-is-pull`, a sink pulled back along the composite is fed as the sink
  -- pulled back along each in turn.
  through-then : {E A B C S T : Set} (t : Trans {E} {A} {B} {S}) (u : Trans {E} {B} {C} {T})
                 (s : S) (q : T) (as : List A)
               → through (thenT t u) (s , q) as ≡ through u q (through t s as)
  through-then t u s q []       = refl
  through-then t u s q (a ∷ as) =
    trans (cong (snd (runT u q (snd (step t s a))) ++_)
                (through-then t u (fst (step t s a)) (fst (runT u q (snd (step t s a)))) as))
          (sym (through-++ u q (snd (step t s a)) (through t (fst (step t s a)) as)))

-- ---------------------------------------------------------------------------
-- 4. A pure arrow is a machine with no state that gives one item per item.

module Pure (I O : Set) where
  Arrow Stateless : Set
  Arrow     = I → O
  Stateless = ⊤ → I → ⊤ × O        -- a Mealy step whose state is the unit

  to : Arrow → Stateless
  to f _ i = tt , f i
  from : Stateless → Arrow
  from m i = snd (m tt i)

  -- THEOREM. The two are the same data.
  pure-is-stateless : (f : Arrow) (i : I) → from (to f) i ≡ f i
  pure-is-stateless f i = refl
  stateless-is-pure : (m : Stateless) (i : I) → to (from m) tt i ≡ m tt i
  stateless-is-pure m i = refl

-- composition is kept: `Link` is `Then`
link-is-then : {A B C : Set} (f : A → B) (g : B → C) (a : A)
             → Pure.to A C (λ x → g (f x)) tt a
             ≡ (tt , snd (Pure.to B C g tt (snd (Pure.to A B f tt a))))
link-is-then f g a = refl

-- ---------------------------------------------------------------------------
-- 5. Steps that may stop: the fan-out of two partial steps yields These.

data Maybe (A : Set) : Set where
  nothing : Maybe A
  just    : A → Maybe A

data These (A B : Set) : Set where
  this  : A → These A B
  that  : B → These A B
  these : A → B → These A B

module Fanout {X A B : Set} where
  -- a step that may stop: a partial map
  _⇀_ : Set → Set → Set
  P ⇀ Q = P → Maybe Q

  pair′ : Maybe A → Maybe B → Maybe (These A B)
  pair′ nothing  nothing  = nothing        -- both stopped: the pair stops
  pair′ (just a) nothing  = just (this a)
  pair′ nothing  (just b) = just (that b)
  pair′ (just a) (just b) = just (these a b)

  pair : (X ⇀ A) → (X ⇀ B) → (X ⇀ These A B)
  pair f g x = pair′ (f x) (g x)

  left : These A B ⇀ A
  left (this a)    = just a
  left (that b)    = nothing
  left (these a b) = just a
  right : These A B ⇀ B
  right (this a)    = nothing
  right (that b)    = just b
  right (these a b) = just b

  _∘′_ : {P Q R : Set} → (Q ⇀ R) → (P ⇀ Q) → (P ⇀ R)
  (g ∘′ f) p with f p
  ... | nothing = nothing
  ... | just q  = g q

  -- THEOREM. Each side of the pair is the step it was built from: one stops, the
  -- other goes on, and the projection says which.
  these-β₁ : (f : X ⇀ A) (g : X ⇀ B) (x : X) → (left ∘′ pair f g) x ≡ f x
  these-β₁ f g x with f x | g x
  ... | nothing | nothing = refl
  ... | just a  | nothing = refl
  ... | nothing | just b  = refl
  ... | just a  | just b  = refl
  these-β₂ : (f : X ⇀ A) (g : X ⇀ B) (x : X) → (right ∘′ pair f g) x ≡ g x
  these-β₂ f g x with f x | g x
  ... | nothing | nothing = refl
  ... | just a  | nothing = refl
  ... | nothing | just b  = refl
  ... | just a  | just b  = refl

  -- THEOREM. And nothing else is in the pair: any step into These is the pair of
  -- its two sides. So These, not the tuple, is the product of steps that may stop.
  these-η : (h : X ⇀ These A B) (x : X) → pair (left ∘′ h) (right ∘′ h) x ≡ h x
  these-η h x with h x
  ... | nothing          = refl
  ... | just (this a)    = refl
  ... | just (that b)    = refl
  ... | just (these a b) = refl
