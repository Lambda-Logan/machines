{-# OPTIONS --without-K --safe #-}

-- Where the Yoneda lemma is the exact statement behind the push/CPS face of a
-- machine, and where it stops. Values only (no borrows, no linearity in Agda).

module Yoneda where

open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List using (List; []; _∷_; _++_; foldl)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.Bool using (Bool; true; false)
open import Data.Unit using (⊤; tt)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

-- THEOREM. A machine with interface (Pos, Dir) given as a lens out of the state
-- system (get, put) is the same data as a coalgebra S → Σ pos. (Dir pos → S).
module Machine (S Pos : Set) (Dir : Pos → Set) where
  Lens Coalg : Set
  Lens  = Σ (S → Pos) (λ get → (s : S) → Dir (get s) → S)
  Coalg = S → Σ Pos (λ p → Dir p → S)

  to : Lens → Coalg
  to (get , put) s = get s , put s
  from : Coalg → Lens
  from c = (λ s → proj₁ (c s)) , (λ s → proj₂ (c s))

  from-to : (l : Lens) → from (to l) ≡ l
  from-to l = refl
  to-from : (c : Coalg) (s : S) → to (from c) s ≡ c s
  to-from c s = refl

-- A sink that does not reply: a set with a step  M → O → M.
-- A piece: something that works on every such sink.
module NoReply (O : Set) where
  Piece : Set₁
  Piece = (M : Set) → (M → O → M) → M → M

  -- naturality in the sink, over maps that commute with the step
  Natural : Piece → Set₁
  Natural p = {M N : Set} (k : M → O → M) (k′ : N → O → N) (h : M → N)
            → ((m : M) (o : O) → h (k m o) ≡ k′ (h m) o)
            → (m : M) → p N k′ (h m) ≡ h (p M k m)

  snoc : List O → O → List O
  snoc xs o = xs ++ (o ∷ [])

  -- the representing sink is (List O, snoc); its universal element is []
  at : Piece → List O
  at p = p (List O) snoc []
  of : List O → Piece
  of xs M k m = foldl k m xs

  foldl-snoc : {M : Set} (k : M → O → M) (m : M) (xs : List O) (o : O)
             → foldl k m (snoc xs o) ≡ k (foldl k m xs) o
  foldl-snoc k m []       o = refl
  foldl-snoc k m (x ∷ xs) o = foldl-snoc k (k m x) xs o

  -- THEOREM (Yoneda). A natural piece is determined by its value at the
  -- universal element: transport along the one map out of the representing sink.
  yoneda : (p : Piece) → Natural p → (M : Set) (k : M → O → M) (m : M)
         → p M k m ≡ of (at p) M k m
  yoneda p nat M k m = nat snoc k (foldl k m) (foldl-snoc k m) []

  foldl-snoc-list : (ys xs : List O) → foldl snoc ys xs ≡ ys ++ xs
  foldl-snoc-list ys []       = sym (++-identityʳ ys)
  foldl-snoc-list ys (x ∷ xs) = trans (foldl-snoc-list (snoc ys x) xs) (++-assoc ys (x ∷ []) xs)

  at-of : (xs : List O) → at (of xs) ≡ xs
  at-of xs = foldl-snoc-list [] xs

-- A sink that replies: a Mealy machine  M → O → R × M.
module Reply (O R Z : Set) where
  Piece : Set₁
  Piece = (M : Set) → (M → O → R × M) → M → Z × M

  Natural : Piece → Set₁
  Natural p = {M N : Set} (k : M → O → R × M) (k′ : N → O → R × N) (h : M → N)
            → ((m : M) (o : O) → k′ (h m) o ≡ (proj₁ (k m o) , h (proj₂ (k m o))))
            → (m : M) → p N k′ (h m) ≡ (proj₁ (p M k m) , h (proj₂ (p M k m)))

  -- a finite program against the sink: push, read the reply, go on; or stop
  data Tree : Set where
    ret : Z → Tree
    ask : O → (R → Tree) → Tree

  run : Tree → Piece
  run (ret z)   M k m = z , m
  run (ask o f) M k m = run (f (proj₁ (k m o))) M k (proj₂ (k m o))

  -- THEOREM. Every such program is natural in the sink.
  run-natural : (t : Tree) → Natural (run t)
  run-natural (ret z)   k k′ h hom m = refl
  run-natural (ask o f) k k′ h hom m rewrite hom m o =
    run-natural (f (proj₁ (k m o))) k k′ h hom (proj₂ (k m o))

open Reply ⊤ Bool Bool

-- Look at what the sink would reply, then keep the old state: the state is used twice.
peek : Piece
peek M k m = proj₁ (k m tt) , m

-- THEOREM. Peeking is natural in the sink ...
peek-natural : Natural peek
peek-natural k k′ h hom m rewrite hom m tt = refl

-- a sink that always replies b, and whose state is `true` after any push
dirty : Bool → Bool → ⊤ → Bool × Bool
dirty b _ _ = b , true

stays-dirty : (b : Bool) (t : Tree) → proj₂ (run t Bool (dirty b) true) ≡ true
stays-dirty b (ret z)   = refl
stays-dirty b (ask o f) = stays-dirty b (f b)

-- THEOREM. ... and it is the run of no program. With replies, naturality in the
-- sink is strictly weaker than "is a program": Yoneda alone does not decide it.
peek-is-no-tree : (t : Tree)
                → ¬ ((M : Set) (k : M → ⊤ → Bool × M) (m : M) → run t M k m ≡ peek M k m)
peek-is-no-tree (ret z) eq
  with trans (sym (cong proj₁ (eq Bool (dirty true) false))) (cong proj₁ (eq Bool (dirty false) false))
... | ()
peek-is-no-tree (ask o f) eq
  with trans (sym (stays-dirty true (f true))) (cong proj₂ (eq Bool (dirty true) false))
... | ()
