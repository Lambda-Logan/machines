{-# OPTIONS --without-K --safe #-}

-- `Cached`: one I/O per distinct request.
--
--   cached-is-world    ASSUMING the world is a function of the request (`w : Req → Ans`),
--                      a cache that holds only answers the world gave answers as the world does.
--   cached-invisible   so every plan gets the same result through the cache.
--   Stateful.*         REFUTATION for a world with state: `Peek, Next, Peek` on a counter
--                      gives (0, 0, 1) and through the cache (0, 0, 0); `Next, Next` gives
--                      (0, 1) and leaves 2, through the cache (0, 0) and leaves 1. The
--                      prototype's `Cached` caches every request, commands included.
--
-- (`Capped` is in `Plans.capped-is-seq`.)

module Tuners where

open import Base

-- Plans against one answer type, one request at a time.
data Plan (Req Ans A : Set) : Set where
  ret : A → Plan Req Ans A
  ask : Req → (Ans → Plan Req Ans A) → Plan Req Ans A

look : {Req Ans : Set} → (Req → Req → Bool) → Req → List (Req × Ans) → Maybe Ans
look eq r []            = nothing
look eq r ((q , a) ∷ c) = if eq r q then just a else look eq r c

module Cached (Req Ans : Set) (w : Req → Ans)
              (eq : Req → Req → Bool) (eq-sound : ∀ p q → eq p q ≡ true → p ≡ q) where

  Cache : Set
  Cache = List (Req × Ans)

  -- Every entry is an answer the world gives.
  Valid : Cache → Set
  Valid = All (λ { (q , a) → a ≡ w q })

  serve : Req → Maybe Ans → Cache → Ans × Cache
  serve r (just a) c = a , c                    -- a hit: no I/O
  serve r nothing  c = w r , (r , w r) ∷ c      -- a miss: one I/O, kept

  cached : Req → Cache → Ans × Cache
  cached r c = serve r (look eq r c) c

  look-valid : ∀ r c → Valid c → ∀ a → look eq r c ≡ just a → a ≡ w r
  look-valid r [] [] a ()
  look-valid r ((q , b) ∷ c) (v ∷ vs) a e = go (eq r q) refl e
    where
      go : ∀ t → eq r q ≡ t → (if t then just b else look eq r c) ≡ just a → a ≡ w r
      go true  t refl = trans v (cong w (sym (eq-sound r q t)))
      go false t e′   = look-valid r c vs a e′

  serve-ok : ∀ r m c → Valid c → (∀ a → m ≡ just a → a ≡ w r)
           → (fst (serve r m c) ≡ w r) × Valid (snd (serve r m c))
  serve-ok r (just a) c v h = h a refl , v
  serve-ok r nothing  c v h = refl , (refl ∷ v)

  -- THEOREM. A valid cache answers as the world does and stays valid.
  cached-is-world : ∀ r c → Valid c → (fst (cached r c) ≡ w r) × Valid (snd (cached r c))
  cached-is-world r c v = serve-ok r (look eq r c) c v (look-valid r c v)

  runWorld : {A : Set} → Plan Req Ans A → A
  runWorld (ret a)   = a
  runWorld (ask r k) = runWorld (k (w r))

  runCached : {A : Set} → Plan Req Ans A → Cache → A
  runCached (ret a)   c = a
  runCached (ask r k) c = runCached (k (fst (cached r c))) (snd (cached r c))

  -- THEOREM. The cache is invisible to every plan.
  cached-invisible : {A : Set} (t : Plan Req Ans A) (c : Cache) → Valid c → runCached t c ≡ runWorld t
  cached-invisible (ret a)   c v = refl
  cached-invisible (ask r k) c v =
    trans (cong (λ a → runCached (k a) (snd (cached r c))) (fst (cached-is-world r c v)))
          (cached-invisible (k (w r)) (snd (cached r c)) (snd (cached-is-world r c v)))

------------------------------------------------------------------------
-- REFUTATION: the same cache in front of a world with state.

module Stateful where

  data Req : Set where Next Peek : Req

  answer : Req → ℕ → ℕ × ℕ
  answer Next d = d , suc d
  answer Peek d = d , d

  eq : Req → Req → Bool
  eq Next Next = true
  eq Peek Peek = true
  eq _    _    = false

  serve : Req → Maybe ℕ → List (Req × ℕ) × ℕ → ℕ × (List (Req × ℕ) × ℕ)
  serve r (just a) (c , d) = a , (c , d)
  serve r nothing  (c , d) = fst (answer r d) , ((r , fst (answer r d)) ∷ c , snd (answer r d))

  cached : Req → List (Req × ℕ) × ℕ → ℕ × (List (Req × ℕ) × ℕ)
  cached r (c , d) = serve r (look eq r c) (c , d)

  -- Ask each request in turn; collect the answers; return them with the world left behind.
  direct : List Req → ℕ → List ℕ × ℕ
  direct []       d = [] , d
  direct (r ∷ rs) d = fst (answer r d) ∷ fst (direct rs (snd (answer r d))) , snd (direct rs (snd (answer r d)))

  through : List Req → List (Req × ℕ) × ℕ → List ℕ × ℕ
  through []       (c , d) = [] , d
  through (r ∷ rs) s       = fst (cached r s) ∷ fst (through rs (snd (cached r s))) , snd (through rs (snd (cached r s)))

  query-stale-direct : direct (Peek ∷ Next ∷ Peek ∷ []) 0 ≡ ((0 ∷ 0 ∷ 1 ∷ []) , 1)
  query-stale-direct = refl

  query-stale-cached : through (Peek ∷ Next ∷ Peek ∷ []) ([] , 0) ≡ ((0 ∷ 0 ∷ 0 ∷ []) , 1)
  query-stale-cached = refl

  command-lost-direct : direct (Next ∷ Next ∷ []) 0 ≡ ((0 ∷ 1 ∷ []) , 2)
  command-lost-direct = refl

  command-lost-cached : through (Next ∷ Next ∷ []) ([] , 0) ≡ ((0 ∷ 0 ∷ []) , 1)
  command-lost-cached = refl

  differ : ¬ (_≡_ {A = List ℕ × ℕ} ((0 ∷ 0 ∷ 1 ∷ []) , 1) ((0 ∷ 0 ∷ 0 ∷ []) , 1))
  differ ()

  cached-visible : ¬ (direct (Peek ∷ Next ∷ Peek ∷ []) 0 ≡ through (Peek ∷ Next ∷ Peek ∷ []) ([] , 0))
  cached-visible = differ
