{-# OPTIONS --safe --without-K #-}

-- TREE FOLDS AND STREAM FOLDS, AND WHEN A WRITING TREE FOLD PAIRS.
--
-- Part 1 (lists). A left fold is the catamorphism of the list into state transformers:
--   foldl-is-cata      foldl f s xs ≡ cata (λ x k s → k (f s x)) id xs s
-- so `Machine::fold` / `MutatedBy` is `cata` at the list shape with carrier S → S.
-- What is NOT the same: the list algebra is the pair (f, unit); a tree algebra has no
-- "unit" slot because its leaves carry the base cases.
--
-- Part 2 (trees, writing). A bottom-up algebra with an effect on a state, the DRIVER owning
-- the order (children left to right, then the node): a fold in the Kleisli category of state.
--   banana-apart       two such algebras, each with its OWN state, paired in one traversal,
--                      give exactly the two separate folds. No side condition.
--   shared-not-banana  with ONE shared state (a log), the paired traversal interleaves the
--                      two algebras' writes: it is not the first fold followed by the second.
--   shared-commutative if the shared state is a commutative monoid that both only add to,
--                      the paired traversal gives the product of the two folds' writes.
-- This is the tuple `MutatedBy`'s rule (the stricter of two contracts) for trees: one sink
-- shared by two writers needs writes that commute; two sinks need nothing.
--
-- Part 3. An algebra that owns the descent (the `Recursor` face: carrier S → B × S) is more
-- than a Kleisli algebra: it may run its children in any order.
--   kleisli-embeds     every Kleisli algebra is such an algebra, with the same fold;
--   descent-order-observable  two descent-owning algebras that visit the children in
--                      opposite orders give different states: no single traversal order
--                      serves both, so they do not pair.

module TreeFold where

open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.List using (List; []; _∷_; _++_; foldl)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

-- ------------------------------------------------------------------ Part 1: lists

module ListFold {A S : Set} (f : S → A → S) where

  -- the catamorphism of the list (foldr), written out
  cata : {B : Set} → (A → B → B) → B → List A → B
  cata step base []       = base
  cata step base (x ∷ xs) = step x (cata step base xs)

  foldl-is-cata : (xs : List A) (s : S) →
                  foldl f s xs ≡ cata (λ x k s′ → k (f s′ x)) (λ s′ → s′) xs s
  foldl-is-cata []       s = refl
  foldl-is-cata (x ∷ xs) s = foldl-is-cata xs (f s x)

-- ------------------------------------------------------------------ trees

data Tree : Set where
  leaf : ℕ → Tree
  node : Tree → Tree → Tree

-- one layer: a leaf's payload, or the two children's results
data Layer (B : Set) : Set where
  leafL : ℕ → Layer B
  nodeL : B → B → Layer B

-- ------------------------------------------------------------------ Part 2: Kleisli folds

-- a bottom-up algebra that also steps a state
Alg : Set → Set → Set
Alg S B = Layer B → S → B × S

-- the driver owns the order: left child, right child, then the node
foldS : {S B : Set} → Alg S B → Tree → S → B × S
foldS alg (leaf p)   s = alg (leafL p) s
foldS alg (node l r) s =
  alg (nodeL (proj₁ (foldS alg l s)) (proj₁ (foldS alg r (proj₂ (foldS alg l s)))))
      (proj₂ (foldS alg r (proj₂ (foldS alg l s))))

unzipL : {A B : Set} → Layer (A × B) → Layer A × Layer B
unzipL (leafL p)   = leafL p , leafL p
unzipL (nodeL x y) = nodeL (proj₁ x) (proj₁ y) , nodeL (proj₂ x) (proj₂ y)

-- the pair, each algebra stepping its own state
pairApart : {S T A B : Set} → Alg S A → Alg T B → Alg (S × T) (A × B)
pairApart f g layer st =
  (proj₁ (f (proj₁ (unzipL layer)) (proj₁ st)) , proj₁ (g (proj₂ (unzipL layer)) (proj₂ st))) ,
  (proj₂ (f (proj₁ (unzipL layer)) (proj₁ st)) , proj₂ (g (proj₂ (unzipL layer)) (proj₂ st)))

banana-apart : {S T A B : Set} (f : Alg S A) (g : Alg T B) (tr : Tree) (s : S) (t : T) →
  foldS (pairApart f g) tr (s , t)
  ≡ ((proj₁ (foldS f tr s) , proj₁ (foldS g tr t)) , (proj₂ (foldS f tr s) , proj₂ (foldS g tr t)))
banana-apart f g (leaf p)   s t = refl
banana-apart f g (node l r) s t
  rewrite banana-apart f g l s t
        | banana-apart f g r (proj₂ (foldS f l s)) (proj₂ (foldS g l t)) = refl

-- one shared state: f steps it, then g
pairShared : {S A B : Set} → Alg S A → Alg S B → Alg S (A × B)
pairShared f g layer s =
  (proj₁ (f (proj₁ (unzipL layer)) s) ,
   proj₁ (g (proj₂ (unzipL layer)) (proj₂ (f (proj₁ (unzipL layer)) s)))) ,
  proj₂ (g (proj₂ (unzipL layer)) (proj₂ (f (proj₁ (unzipL layer)) s)))

-- two writers into one log: f writes 1 at every node and leaf, g writes 2
logs : ℕ → Alg (List ℕ) ℕ
logs k _ log = 0 , log ++ (k ∷ [])

two : Tree
two = node (leaf 0) (leaf 0)

-- the paired traversal's log
shared-log : proj₂ (foldS (pairShared (logs 1) (logs 2)) two [])
           ≡ 1 ∷ 2 ∷ 1 ∷ 2 ∷ 1 ∷ 2 ∷ []
shared-log = refl

-- the first fold, then the second, on the same log
in-turn-log : proj₂ (foldS (logs 2) two (proj₂ (foldS (logs 1) two [])))
            ≡ 1 ∷ 1 ∷ 1 ∷ 2 ∷ 2 ∷ 2 ∷ []
in-turn-log = refl

shared-not-banana :
  ¬ (proj₂ (foldS (pairShared (logs 1) (logs 2)) two [])
     ≡ proj₂ (foldS (logs 2) two (proj₂ (foldS (logs 1) two []))))
shared-not-banana ()

-- writers into a commutative semigroup: the shared pair is lawful
module Commutative
  (W : Set) (_∙_ : W → W → W)
  (assoc : ∀ a b c → (a ∙ b) ∙ c ≡ a ∙ (b ∙ c))
  (comm  : ∀ a b → a ∙ b ≡ b ∙ a)
  where

  -- an algebra that adds `w layer` to the state and gives `out layer`
  writes : {B : Set} → (Layer B → B) → (Layer B → W) → Alg W B
  writes out w layer s = out layer , (s ∙ w layer)

  -- its result, and everything it adds over a tree, as one value
  tot : {B : Set} → (Layer B → B) → (Layer B → W) → Tree → B × W
  tot out w (leaf p)   = out (leafL p) , w (leafL p)
  tot out w (node l r) =
    out (nodeL (proj₁ (tot out w l)) (proj₁ (tot out w r))) ,
    ((proj₂ (tot out w l) ∙ proj₂ (tot out w r))
       ∙ w (nodeL (proj₁ (tot out w l)) (proj₁ (tot out w r))))

  -- one writer alone: the state after is the state before, then its total
  fold-tot : {B : Set} (out : Layer B → B) (w : Layer B → W) (tr : Tree) (s : W) →
             foldS (writes out w) tr s ≡ (proj₁ (tot out w tr) , s ∙ proj₂ (tot out w tr))
  fold-tot out w (leaf p)   s = refl
  fold-tot out w (node l r) s
    rewrite fold-tot out w l s
          | fold-tot out w r (s ∙ proj₂ (tot out w l)) =
    cong (λ z → out (nodeL (proj₁ (tot out w l)) (proj₁ (tot out w r))) , z)
         (trans (cong (_∙ w (nodeL (proj₁ (tot out w l)) (proj₁ (tot out w r))))
                      (assoc s (proj₂ (tot out w l)) (proj₂ (tot out w r))))
                (assoc s (proj₂ (tot out w l) ∙ proj₂ (tot out w r))
                         (w (nodeL (proj₁ (tot out w l)) (proj₁ (tot out w r))))))

  medial : ∀ a b c d → (a ∙ b) ∙ (c ∙ d) ≡ (a ∙ c) ∙ (b ∙ d)
  medial a b c d =
    trans (assoc a b (c ∙ d))
   (trans (cong (a ∙_) (sym (assoc b c d)))
   (trans (cong (λ z → a ∙ (z ∙ d)) (comm b c))
   (trans (cong (a ∙_) (assoc c b d))
          (sym (assoc a c (b ∙ d))))))

  rearrange : ∀ s xl yl xr yr a b →
    (((s ∙ (xl ∙ yl)) ∙ (xr ∙ yr)) ∙ a) ∙ b ≡ s ∙ (((xl ∙ xr) ∙ a) ∙ ((yl ∙ yr) ∙ b))
  rearrange s xl yl xr yr a b =
    trans (assoc ((s ∙ (xl ∙ yl)) ∙ (xr ∙ yr)) a b)
   (trans (cong (_∙ (a ∙ b)) (assoc s (xl ∙ yl) (xr ∙ yr)))
   (trans (assoc s ((xl ∙ yl) ∙ (xr ∙ yr)) (a ∙ b))
   (cong (s ∙_)
     (trans (cong (_∙ (a ∙ b)) (medial xl yl xr yr))
            (medial (xl ∙ xr) (yl ∙ yr) a b)))))

  -- two writers sharing the state, paired in one traversal: the two results, and the state
  -- before, then the first's total, then the second's. With `fold-tot`, that is what the
  -- two folds give when run one after the other.
  shared-commutative :
    {A B : Set} (oA : Layer A → A) (wA : Layer A → W) (oB : Layer B → B) (wB : Layer B → W)
    (tr : Tree) (s : W) →
    foldS (pairShared (writes oA wA) (writes oB wB)) tr s
    ≡ ((proj₁ (tot oA wA tr) , proj₁ (tot oB wB tr)) ,
       s ∙ (proj₂ (tot oA wA tr) ∙ proj₂ (tot oB wB tr)))
  shared-commutative oA wA oB wB (leaf p)   s =
    cong (λ z → (oA (leafL p) , oB (leafL p)) , z) (assoc s (wA (leafL p)) (wB (leafL p)))
  shared-commutative oA wA oB wB (node l r) s
    rewrite shared-commutative oA wA oB wB l s
          | shared-commutative oA wA oB wB r (s ∙ (proj₂ (tot oA wA l) ∙ proj₂ (tot oB wB l))) =
    cong (λ z → (oA (nodeL (proj₁ (tot oA wA l)) (proj₁ (tot oA wA r))) ,
                 oB (nodeL (proj₁ (tot oB wB l)) (proj₁ (tot oB wB r)))) , z)
         (rearrange s (proj₂ (tot oA wA l)) (proj₂ (tot oB wB l))
                      (proj₂ (tot oA wA r)) (proj₂ (tot oB wB r))
                      (wA (nodeL (proj₁ (tot oA wA l)) (proj₁ (tot oA wA r))))
                      (wB (nodeL (proj₁ (tot oB wB l)) (proj₁ (tot oB wB r)))))

-- ------------------------------------------------------------------ Part 3: owning the descent

-- the carrier-enriched algebra: children arrive as computations, the algebra runs them
Desc : Set → Set → Set
Desc S B = Layer (S → B × S) → S → B × S

run : {S B : Set} → Desc S B → Tree → S → B × S
run d (leaf p)   = d (leafL p)
run d (node l r) = d (nodeL (run d l) (run d r))

-- every Kleisli algebra, as a descent-owning one: run the children left to right, then act
embed : {S B : Set} → Alg S B → Desc S B
embed alg (leafL p)   s = alg (leafL p) s
embed alg (nodeL l r) s =
  alg (nodeL (proj₁ (l s)) (proj₁ (r (proj₂ (l s))))) (proj₂ (r (proj₂ (l s))))

kleisli-embeds : {S B : Set} (alg : Alg S B) (tr : Tree) (s : S) →
                 run (embed alg) tr s ≡ foldS alg tr s
kleisli-embeds alg (leaf p)   s = refl
kleisli-embeds alg (node l r) s
  rewrite kleisli-embeds alg l s
        | kleisli-embeds alg r (proj₂ (foldS alg l s)) = refl

-- two descent-owning algebras: both log each leaf's payload; one goes left first, one right
leftFirst rightFirst : Desc (List ℕ) ℕ
leftFirst (leafL p)   log = 0 , log ++ (p ∷ [])
leftFirst (nodeL l r) log = r (proj₂ (l log))
rightFirst (leafL p)   log = 0 , log ++ (p ∷ [])
rightFirst (nodeL l r) log = l (proj₂ (r log))

ab : Tree
ab = node (leaf 1) (leaf 2)

-- the order of descent is observable in the state, so a traversal in one order cannot
-- stand for both algebras: descent-owning algebras do not pair.
descent-order-observable :
  (proj₂ (run leftFirst ab []) ≡ 1 ∷ 2 ∷ []) × (proj₂ (run rightFirst ab []) ≡ 2 ∷ 1 ∷ [])
descent-order-observable = refl , refl
