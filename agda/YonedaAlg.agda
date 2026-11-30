{-# OPTIONS --without-K --safe #-}

-- The same question as Yoneda.agda, for ANY interface polynomial (Sh, Pos), with the
-- sink presented the other way round: as an algebra (it is handed the rest of the
-- piece as a continuation) instead of as a state machine that replies.

module YonedaAlg where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)

module _ (Sh : Set) (Pos : Sh → Set) (Z : Set) where

  -- an algebra of the polynomial  Σ s. y^(Pos s):  one operation per shape s,
  -- taking one continuation per reply in Pos s
  Alg : Set → Set
  Alg M = (s : Sh) → (Pos s → M) → M

  -- the free monad on the polynomial, at Z: finite programs
  data Free : Set where
    ret : Z → Free
    op  : (s : Sh) → (Pos s → Free) → Free

  -- a piece: works on every algebra, given what to do with its result
  Piece : Set₁
  Piece = (M : Set) → Alg M → (Z → M) → M

  -- naturality over algebra homomorphisms
  Natural : Piece → Set₁
  Natural p = {M N : Set} (a : Alg M) (b : Alg N) (h : M → N)
            → ((s : Sh) (f : Pos s → M) → h (a s f) ≡ b s (λ x → h (f x)))
            → (r : Z → M) → p N b (λ z → h (r z)) ≡ h (p M a r)

  fold : {M : Set} → Alg M → (Z → M) → Free → M
  fold a r (ret z)  = r z
  fold a r (op s f) = a s (λ x → fold a r (f x))

  -- the representing algebra is (Free, op); its universal element is ret
  at : Piece → Free
  at p = p Free op ret
  of : Free → Piece
  of t M a r = fold a r t

  -- THEOREM (Yoneda, any polynomial). A piece natural in an algebra-style sink
  -- IS a finite program: its value at the free algebra, folded. No linearity needed.
  yoneda : (p : Piece) → Natural p → (M : Set) (a : Alg M) (r : Z → M)
         → p M a r ≡ of (at p) M a r
  yoneda p nat M a r = nat op a (fold a r) (λ s f → refl) ret

  -- equality of programs, pointwise in the continuations (no function extensionality)
  data _≈_ : Free → Free → Set where
    ret≈ : (z : Z) → ret z ≈ ret z
    op≈  : (s : Sh) {f g : Pos s → Free} → ((x : Pos s) → f x ≈ g x) → op s f ≈ op s g

  -- THEOREM. The round trip on programs is the identity.
  at-of : (t : Free) → at (of t) ≈ t
  at-of (ret z)  = ret≈ z
  at-of (op s f) = op≈ s (λ x → at-of (f x))
