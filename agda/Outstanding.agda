{-# OPTIONS --without-K --safe #-}

-- The open concurrency items, against the models in Concurrent.agda and
-- Events.agda: per-request independence, nested products, failure.

module Outstanding where

open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.List using (List; []; _∷_)
open import Data.Bool using (Bool; true; false)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; subst)

open import Concurrent
open import Events

------------------------------------------------------------------------
-- (1) Per-request independence. If every event of request p commutes
-- with every event of request q, for each p one side can ask and each q
-- the other can, the expanded computations are Apart, so `Events.Overlap.events≡in-turn` applies.

module PerRequest
  (Req : Set) (Resp : Req → Set) (Ev : Set) (Out : Ev → Set)
  (D : Set) (step : (e : Ev) → D → Out e × D)
  (h : (q : Req) → Requests.Free Ev Out (Resp q))
  (I : Ev → Ev → Set)
  (comm : (p q : Ev) → I p q → (d : D) →
      (proj₁ (step q (proj₂ (step p d))) ≡ proj₁ (step q d))
    × (proj₁ (step p (proj₂ (step q d))) ≡ proj₁ (step p d))
    × (proj₂ (step q (proj₂ (step p d))) ≡ proj₂ (step p (proj₂ (step q d)))))
  where

  open Nested Req Resp Ev Out D step h
  open EH.Independent I comm
  open Overlap I comm

  -- e occurs somewhere in the event tree t
  data _∈ₜ_ {X : Set} (e : Ev) : E.Free X → Set where
    here  : {k : Out e → E.Free X} → e ∈ₜ E.ask e k
    there : {e′ : Ev} {k : Out e′ → E.Free X} (r : Out e′) → e ∈ₜ k r → e ∈ₜ E.ask e′ k

  R : Req → Req → Set
  R p q = (e′ : Ev) → e′ ∈ₜ h p → (e : Ev) → e ∈ₜ h q → I e′ e

  data RClear (q : Req) {A : Set} : O.Free A → Set where
    pure : (a : A) → RClear q (O.pure a)
    ask  : {p : Req} {k : Resp p → O.Free A}
         → R p q → ((r : Resp p) → RClear q (k r)) → RClear q (O.ask p k)

  data RApart {A B : Set} (m : O.Free A) : O.Free B → Set where
    pure : (b : B) → RApart m (O.pure b)
    ask  : {q : Req} {k : Resp q → O.Free B}
         → RClear q m → ((r : Resp q) → RApart m (k r)) → RApart m (O.ask q k)

  clear-bind : {X A : Set} (e : Ev) (t : E.Free X) (f : X → E.Free A)
             → ((e′ : Ev) → e′ ∈ₜ t → I e′ e) → ((x : X) → Clear e (f x))
             → Clear e (bind t f)
  clear-bind e (E.pure x)   f ok rest = rest x
  clear-bind e (E.ask e′ k) f ok rest =
    ask (ok e′ here) (λ r → clear-bind e (k r) f (λ e″ m → ok e″ (there r m)) rest)

  clear-expand : {A : Set} {q : Req} (m : O.Free A) → RClear q m
               → (e : Ev) → e ∈ₜ h q → Clear e (expand m)
  clear-expand (O.pure a)  _           e mem = pure a
  clear-expand (O.ask p k) (ask rpq f) e mem =
    clear-bind e (h p) (λ r → expand (k r))
               (λ e′ m′ → rpq e′ m′ e mem)
               (λ r → clear-expand (k r) (f r) e mem)

  apart-bind : {X A B : Set} (M : E.Free A) (t : E.Free X) (g : X → E.Free B)
             → ((e : Ev) → e ∈ₜ t → Clear e M) → ((x : X) → Apart M (g x))
             → Apart M (bind t g)
  apart-bind M (E.pure x)  g ok rest = rest x
  apart-bind M (E.ask e k) g ok rest =
    ask (ok e here) (λ r → apart-bind M (k r) g (λ e′ m → ok e′ (there r m)) rest)

  -- THEOREM. Request-level independence gives event-level Apart.
  per-request : {A B : Set} (m : O.Free A) (n : O.Free B) → RApart m n
              → Apart (expand m) (expand n)
  per-request m (O.pure b)  _          = pure b
  per-request m (O.ask q k) (ask rc f) =
    apart-bind (expand m) (h q) (λ r → expand (k r))
               (λ e mem → clear-expand m rc e mem)
               (λ r → per-request m (k r) (f r))

  per-request-in-turn : {A B : Set} (s : List Bool) (m : O.Free A) (n : O.Free B) (d : D)
                      → RApart m n → EH.par s (expand m) (expand n) d ≡ OH.seq m n d
  per-request-in-turn s m n d ra = events≡in-turn s m n d (per-request m n ra)

------------------------------------------------------------------------
-- (2) Nested products. A product node is a tree in its own right
-- (`interleave`), so products nest; independence survives nesting.

module NAry
  (Req : Set) (Resp : Req → Set) (D : Set) (answer : (q : Req) → D → Resp q × D)
  (I : Req → Req → Set)
  (comm : (p q : Req) → I p q → (d : D) →
      (proj₁ (answer q (proj₂ (answer p d))) ≡ proj₁ (answer q d))
    × (proj₁ (answer p (proj₂ (answer q d))) ≡ proj₁ (answer p d))
    × (proj₂ (answer q (proj₂ (answer p d))) ≡ proj₂ (answer p (proj₂ (answer q d)))))
  where

  open Requests Req Resp
  open Handler D answer
  open Independent I comm

  bindF : {X A : Set} → Free X → (X → Free A) → Free A
  bindF (pure x)  f = f x
  bindF (ask q k) f = ask q (λ r → bindF (k r) f)

  seqT : {A B : Set} → Free A → Free B → Free (A × B)
  seqT m n = bindF m (λ a → bindF n (λ b → pure (a , b)))

  -- the product node as a tree; mirrors `par` clause for clause
  interleave : {A B : Set} → List Bool → Free A → Free B → Free (A × B)
  interleave []          m         n         = seqT m n
  interleave (true  ∷ s) (pure a)  n         = seqT (pure a) n
  interleave (true  ∷ s) (ask q k) n         = ask q (λ r → interleave s (k r) n)
  interleave (false ∷ s) m         (pure b)  = seqT m (pure b)
  interleave (false ∷ s) m         (ask q k) = ask q (λ r → interleave s m (k r))

  interp-bindF : {X A : Set} (m : Free X) (f : X → Free A) (d : D)
               → interp (bindF m f) d ≡ interp (f (proj₁ (interp m d))) (proj₂ (interp m d))
  interp-bindF (pure x)  f d = refl
  interp-bindF (ask q k) f d = interp-bindF (k (proj₁ (answer q d))) f (proj₂ (answer q d))

  interp-seqT : {A B : Set} (m : Free A) (n : Free B) (d : D) → interp (seqT m n) d ≡ seq m n d
  interp-seqT m n d =
    trans (interp-bindF m _ d)
          (interp-bindF n (λ b → pure (proj₁ (interp m d) , b)) (proj₂ (interp m d)))

  interleave-par : {A B : Set} (s : List Bool) (m : Free A) (n : Free B) (d : D)
                 → interp (interleave s m n) d ≡ par s m n d
  interleave-par []          m         n         d = interp-seqT m n d
  interleave-par (true  ∷ s) (pure a)  n         d = interp-seqT (pure a) n d
  interleave-par (true  ∷ s) (ask q k) n         d =
    interleave-par s (k (proj₁ (answer q d))) n (proj₂ (answer q d))
  interleave-par (false ∷ s) m         (pure b)  d = interp-seqT m (pure b) d
  interleave-par (false ∷ s) m         (ask q k) d =
    interleave-par s m (k (proj₁ (answer q d))) (proj₂ (answer q d))

  clear-bindF : {X A : Set} {q : Req} {m : Free X} {f : X → Free A}
              → Clear q m → ((x : X) → Clear q (f x)) → Clear q (bindF m f)
  clear-bindF (pure a)  rest = rest a
  clear-bindF (ask i c) rest = ask i (λ r → clear-bindF (c r) rest)

  clear-seqT : {A B : Set} {q : Req} {m : Free A} {n : Free B}
             → Clear q m → Clear q n → Clear q (seqT m n)
  clear-seqT cm cn = clear-bindF cm (λ a → clear-bindF cn (λ b → pure (a , b)))

  clear-interleave : {A B : Set} {q : Req} (s : List Bool) {m : Free A} {n : Free B}
                   → Clear q m → Clear q n → Clear q (interleave s m n)
  clear-interleave []          cm        cn        = clear-seqT cm cn
  clear-interleave (true  ∷ s) (pure a)  cn        = clear-seqT (pure a) cn
  clear-interleave (true  ∷ s) (ask i c) cn        = ask i (λ r → clear-interleave s (c r) cn)
  clear-interleave (false ∷ s) {m = pure a}  (pure .a) (pure b)  = clear-seqT (pure a) (pure b)
  clear-interleave (false ∷ s) {m = ask p k} (ask i c) (pure b)  = clear-seqT (ask i c) (pure b)
  clear-interleave (false ∷ s) cm        (ask i c) = ask i (λ r → clear-interleave s cm (c r))

  apart-bindF : {X A B : Set} {M : Free A} {t : Free X} {g : X → Free B}
              → Apart M t → ((x : X) → Apart M (g x)) → Apart M (bindF t g)
  apart-bindF (pure x)   rest = rest x
  apart-bindF (ask cl f) rest = ask cl (λ r → apart-bindF (f r) rest)

  apart-seqT : {A B C : Set} {M : Free C} {m : Free A} {n : Free B}
             → Apart M m → Apart M n → Apart M (seqT m n)
  apart-seqT am an = apart-bindF am (λ a → apart-bindF an (λ b → pure (a , b)))

  -- independence of M from both sides survives interleaving them (right nesting)
  apart-interleave : {A B C : Set} {M : Free C} (s : List Bool) {m : Free A} {n : Free B}
                   → Apart M m → Apart M n → Apart M (interleave s m n)
  apart-interleave []          am         an         = apart-seqT am an
  apart-interleave (true  ∷ s) (pure a)   an         = apart-seqT (pure a) an
  apart-interleave (true  ∷ s) (ask cl f) an         = ask cl (λ r → apart-interleave s (f r) an)
  apart-interleave (false ∷ s) {m = pure a}  am (pure b) = apart-seqT am (pure b)
  apart-interleave (false ∷ s) {m = ask p k} am (pure b) = apart-seqT am (pure b)
  apart-interleave (false ∷ s) am         (ask cl f) = ask cl (λ r → apart-interleave s am (f r))

  -- ... and so does independence from M (left nesting)
  apart-left : {A B C : Set} (s : List Bool) {m : Free A} {n : Free B} {c : Free C}
             → Apart m c → Apart n c → Apart (interleave s m n) c
  apart-left s (pure b)    _             = pure b
  apart-left s (ask clm f) (ask cln g)   = ask (clear-interleave s clm cln) (λ r → apart-left s (f r) (g r))

  seq-cong : {A B : Set} (a : Free A) {x y : Free B}
           → ((d : D) → interp x d ≡ interp y d) → (d : D) → seq a x d ≡ seq a y d
  seq-cong a {x} {y} e d =
    cong (λ z → ((proj₁ (interp a d) , proj₁ z) , proj₂ z)) (e (proj₂ (interp a d)))

  -- THEOREM. Three computations, any two independent, interleaved by
  -- nested product nodes under any schedules: same as a, then b, then c.
  three : {A B C : Set} (s₁ s₂ : List Bool) (a : Free A) (b : Free B) (c : Free C) (d : D)
        → Apart a b → Apart a c → Apart b c
        → interp (interleave s₁ a (interleave s₂ b c)) d ≡ interp (seqT a (seqT b c)) d
  three s₁ s₂ a b c d ab ac bc =
    trans (interleave-par s₁ a (interleave s₂ b c) d)
    (trans (apart⇒in-turn s₁ a (interleave s₂ b c) d (apart-interleave s₂ ab ac))
    (trans (seq-cong a {interleave s₂ b c} {seqT b c} inner d)
           (sym (interp-seqT a (seqT b c) d))))
    where
      inner : (d′ : D) → interp (interleave s₂ b c) d′ ≡ interp (seqT b c) d′
      inner d′ = trans (interleave-par s₂ b c d′)
                 (trans (apart⇒in-turn s₂ b c d′ bc) (sym (interp-seqT b c d′)))

------------------------------------------------------------------------
-- (3) Products with failure. A computation ends in inj₁ (success) or
-- inj₂ (an error). In turn: if the left fails, the right never starts.
-- Together: the first side to fail stops the other where it stands.

module FailureDefs
  (Req : Set) (Resp : Req → Set) (D : Set) (answer : (q : Req) → D → Resp q × D)
  (Er : Set)
  where

  open Requests Req Resp
  open Handler D answer

  IsOk : {X : Set} → X ⊎ Er → Set
  IsOk (inj₁ _) = ⊤
  IsOk (inj₂ _) = ⊥

  IsFail : {X : Set} → X ⊎ Er → Set
  IsFail (inj₁ _) = ⊥
  IsFail (inj₂ _) = ⊤

  selR : {A B : Set} → A → (B ⊎ Er) × D → ((A × B) ⊎ Er) × D
  selR a (inj₁ b , d) = inj₁ (a , b) , d
  selR a (inj₂ e , d) = inj₂ e , d

  selL : {A B : Set} → B → (A ⊎ Er) × D → ((A × B) ⊎ Er) × D
  selL b (inj₁ a , d) = inj₁ (a , b) , d
  selL b (inj₂ e , d) = inj₂ e , d

  sel : {A B : Set} → (A ⊎ Er) × D → Free (B ⊎ Er) → ((A × B) ⊎ Er) × D
  sel (inj₂ e , d) n = inj₂ e , d
  sel (inj₁ a , d) n = selR a (interp n d)

  -- in turn, short-circuiting
  seqSC : {A B : Set} → Free (A ⊎ Er) → Free (B ⊎ Er) → D → ((A × B) ⊎ Er) × D
  seqSC m n d = sel (interp m d) n

  -- together, short-circuiting
  parSC : {A B : Set} → List Bool → Free (A ⊎ Er) → Free (B ⊎ Er) → D → ((A × B) ⊎ Er) × D
  parSC s           (pure (inj₂ e)) n               d = inj₂ e , d
  parSC s           (pure (inj₁ a)) n               d = selR a (interp n d)
  parSC s           (ask p k)       (pure (inj₂ e)) d = inj₂ e , d
  parSC s           (ask p k)       (pure (inj₁ b)) d = selL b (interp (ask p k) d)
  parSC []          (ask p k)       (ask q k′)      d = seqSC (ask p k) (ask q k′) d
  parSC (true  ∷ s) (ask p k)       (ask q k′)      d =
    parSC s (k (proj₁ (answer p d))) (ask q k′) (proj₂ (answer p d))
  parSC (false ∷ s) (ask p k)       (ask q k′)      d =
    parSC s (ask p k) (k′ (proj₁ (answer q d))) (proj₂ (answer q d))

module Failure
  (Req : Set) (Resp : Req → Set) (D : Set) (answer : (q : Req) → D → Resp q × D)
  (Er : Set)
  (I : Req → Req → Set)
  (comm : (p q : Req) → I p q → (d : D) →
      (proj₁ (answer q (proj₂ (answer p d))) ≡ proj₁ (answer q d))
    × (proj₁ (answer p (proj₂ (answer q d))) ≡ proj₁ (answer p d))
    × (proj₂ (answer q (proj₂ (answer p d))) ≡ proj₂ (answer p (proj₂ (answer q d)))))
  where

  open Requests Req Resp
  open Handler D answer
  open Independent I comm
  open FailureDefs Req Resp D answer Er

  private
    never-ok : {A B : Set} (e : Er) (x : (A ⊎ Er) × D)
             → IsOk (proj₁ (sel {B = B} x (pure (inj₂ e)))) → ⊥
    never-ok e (inj₁ a , d) ()
    never-ok e (inj₂ _ , d) ()

    always-fail : {A B : Set} (e : Er) (x : (A ⊎ Er) × D)
                → IsFail (proj₁ (sel {B = B} x (pure (inj₂ e))))
    always-fail e (inj₁ a , d) = tt
    always-fail e (inj₂ _ , d) = tt

    selL-sel : {A B : Set} (b : B) (x : (A ⊎ Er) × D) → selL b x ≡ sel x (pure (inj₁ b))
    selL-sel b (inj₁ a , d) = refl
    selL-sel b (inj₂ e , d) = refl

    ok-left : {A B : Set} (n : Free (B ⊎ Er)) (x : (A ⊎ Er) × D)
            → IsOk (proj₁ (sel x n)) → IsOk (proj₁ x)
    ok-left n (inj₁ a , d) _ = tt
    ok-left n (inj₂ e , d) ()

    -- one right-hand request slides past the whole left-hand computation
    slide-sel : {A B : Set} (q : Req) (k′ : Resp q → Free (B ⊎ Er))
                (x x′ : (A ⊎ Er) × D) (r : Resp q)
              → proj₁ x′ ≡ proj₁ x
              → proj₂ x′ ≡ proj₂ (answer q (proj₂ x))
              → proj₁ (answer q (proj₂ x)) ≡ r
              → (proj₁ (sel x′ (k′ r)) ≡ proj₁ (sel x (ask q k′)))
              × (IsOk (proj₁ x) → sel x′ (k′ r) ≡ sel x (ask q k′))
    slide-sel q k′ (inj₁ a , d) (.(inj₁ a) , .(proj₂ (answer q d))) .(proj₁ (answer q d)) refl refl refl
      = refl , (λ _ → refl)
    slide-sel q k′ (inj₂ e , d) (.(inj₂ e) , d′) r refl _ _
      = refl , (λ ())

    slid : {A B : Set} (q : Req) (k′ : Resp q → Free (B ⊎ Er)) (m : Free (A ⊎ Er)) (d : D)
         → Clear q m
         → (proj₁ (seqSC m (k′ (proj₁ (answer q d))) (proj₂ (answer q d)))
             ≡ proj₁ (seqSC m (ask q k′) d))
         × (IsOk (proj₁ (interp m d))
             → seqSC m (k′ (proj₁ (answer q d))) (proj₂ (answer q d)) ≡ seqSC m (ask q k′) d)
    slid q k′ m d cl =
      slide-sel q k′ (interp m d) (interp m (proj₂ (answer q d))) (proj₁ (answer q d))
                (slide-val m q d cl) (slide-st m q d cl) (slide-rsp m q d cl)

  -- THEOREM. If running in turn succeeds, running together gives the
  -- same results and the same final state.
  success-agrees : {A B : Set} (s : List Bool) (m : Free (A ⊎ Er)) (n : Free (B ⊎ Er)) (d : D)
                 → Apart m n → IsOk (proj₁ (seqSC m n d)) → parSC s m n d ≡ seqSC m n d
  success-agrees s           (pure (inj₂ e)) n               d ap ()
  success-agrees s           (pure (inj₁ a)) n               d ap ok = refl
  success-agrees s           (ask p k)       (pure (inj₂ e)) d ap ok =
    ⊥-elim (never-ok e (interp (ask p k) d) ok)
  success-agrees s           (ask p k)       (pure (inj₁ b)) d ap ok = selL-sel b (interp (ask p k) d)
  success-agrees []          (ask p k)       (ask q k′)      d ap ok = refl
  success-agrees (true  ∷ s) (ask p k)       (ask q k′)      d ap ok =
    success-agrees s (k (proj₁ (answer p d))) (ask q k′) (proj₂ (answer p d))
                   (advance ap (proj₁ (answer p d))) ok
  success-agrees (false ∷ s) (ask p k)       (ask q k′)      d (ask cl f) ok =
    trans (success-agrees s (ask p k) (k′ (proj₁ (answer q d))) (proj₂ (answer q d))
                          (f (proj₁ (answer q d)))
                          (subst IsOk (sym (proj₁ sl)) ok))
          full
    where
      sl   = slid q k′ (ask p k) d cl
      full = proj₂ sl (ok-left (ask q k′) (interp (ask p k) d) ok)

  -- THEOREM. Failure in turn ⇔ failure together.
  fail-together : {A B : Set} (s : List Bool) (m : Free (A ⊎ Er)) (n : Free (B ⊎ Er)) (d : D)
                → Apart m n → IsFail (proj₁ (seqSC m n d)) → IsFail (proj₁ (parSC s m n d))
  fail-together s           (pure (inj₂ e)) n               d ap fl = tt
  fail-together s           (pure (inj₁ a)) n               d ap fl = fl
  fail-together s           (ask p k)       (pure (inj₂ e)) d ap fl = tt
  fail-together s           (ask p k)       (pure (inj₁ b)) d ap fl =
    subst (λ z → IsFail (proj₁ z)) (sym (selL-sel b (interp (ask p k) d))) fl
  fail-together []          (ask p k)       (ask q k′)      d ap fl = fl
  fail-together (true  ∷ s) (ask p k)       (ask q k′)      d ap fl =
    fail-together s (k (proj₁ (answer p d))) (ask q k′) (proj₂ (answer p d))
                  (advance ap (proj₁ (answer p d))) fl
  fail-together (false ∷ s) (ask p k)       (ask q k′)      d (ask cl f) fl =
    fail-together s (ask p k) (k′ (proj₁ (answer q d))) (proj₂ (answer q d))
                  (f (proj₁ (answer q d)))
                  (subst IsFail (sym (proj₁ (slid q k′ (ask p k) d cl))) fl)

  fail-in-turn : {A B : Set} (s : List Bool) (m : Free (A ⊎ Er)) (n : Free (B ⊎ Er)) (d : D)
               → Apart m n → IsFail (proj₁ (parSC s m n d)) → IsFail (proj₁ (seqSC m n d))
  fail-in-turn s           (pure (inj₂ e)) n               d ap fl = tt
  fail-in-turn s           (pure (inj₁ a)) n               d ap fl = fl
  fail-in-turn s           (ask p k)       (pure (inj₂ e)) d ap fl = always-fail e (interp (ask p k) d)
  fail-in-turn s           (ask p k)       (pure (inj₁ b)) d ap fl =
    subst (λ z → IsFail (proj₁ z)) (selL-sel b (interp (ask p k) d)) fl
  fail-in-turn []          (ask p k)       (ask q k′)      d ap fl = fl
  fail-in-turn (true  ∷ s) (ask p k)       (ask q k′)      d ap fl =
    fail-in-turn s (k (proj₁ (answer p d))) (ask q k′) (proj₂ (answer p d))
                 (advance ap (proj₁ (answer p d))) fl
  fail-in-turn (false ∷ s) (ask p k)       (ask q k′)      d (ask cl f) fl =
    subst IsFail (proj₁ (slid q k′ (ask p k) d cl))
          (fail-in-turn s (ask p k) (k′ (proj₁ (answer q d))) (proj₂ (answer q d))
                        (f (proj₁ (answer q d))) fl)

-- Everything below commutes (a tick counter), and the two runs still differ.
module FailureInstances where
  open Requests ⊤ (λ _ → ⊤)
  open FailureDefs ⊤ (λ _ → ⊤) ℕ (λ _ d → tt , suc d) Bool

  fails-after-one : Free (⊤ ⊎ Bool)
  fails-after-one = ask tt (λ _ → pure (inj₂ true))

  fails-now : Free (⊤ ⊎ Bool)
  fails-now = pure (inj₂ false)

  -- THEOREM. Which error is reported can differ: in turn the left's,
  -- together the right's, when the right fails first.
  error-differs : ¬ (proj₁ (parSC [] fails-after-one fails-now 0)
                     ≡ proj₁ (seqSC fails-after-one fails-now 0))
  error-differs ()

  -- THEOREM. What is left behind can differ: in turn the right never
  -- starts; together it ran one request before the left failed.
  leftover-differs : ¬ (parSC (false ∷ []) fails-after-one (ask tt (λ _ → pure (inj₁ tt))) 0
                        ≡ seqSC fails-after-one (ask tt (λ _ → pure (inj₁ tt))) 0)
  leftover-differs ()
