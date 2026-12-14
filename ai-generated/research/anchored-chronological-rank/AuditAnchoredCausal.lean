module

import RKCert.ReviewedNative.Chronological.AnchoredCausal

open Module RKResearch.Certified.Graded.Chronological

#check @anchored_causal_rank_jump
#print axioms anchored_causal_rank_jump

variable {K : Type*} [Field K] {s : ℕ}

-- k=1, gap 0, width 3
example
    (U V : Submodule K (Stages K (s + 1))) (inc : U ≤ V)
    (T : Stages K (s + 1) →ₗ[K] Stages K (s + 1)) (weak : WeakCausal T)
    (x : Stages K (s + 1)) (E : Fin 3 → Stages K (s + 1))
    (sep : ∀ a, Fintype.linearCombination K E a ∈ U → a = 0)
    (closedT : U ≤ V.comap T) (closedC : U ≤ V.comap (LinearMap.mulLeft K x))
    (clock : ∀ k : Fin 2, ((k.val + 1 : ℕ) : K) • E k.succ =
      LinearMap.mulLeft K x (E k.castSucc))
    (prim : ∀ k : Fin 2, E k.succ - T (E k.castSucc) ∈ V)
    (origin : ∀ v ∈ V, v 0 = 0) (nz : E 0 0 ≠ 0)
    (seed : ((3 : ℕ) : K) • T (E (Fin.last 2)) - LinearMap.mulLeft K x (E (Fin.last 2)) ∈ V)
    :
    finrank K U + 1 ≤ finrank K V :=
  anchored_causal_rank_jump (e := 0) U V inc T weak x E sep closedT closedC clock prim origin nz seed
    (Or.inl rfl) (by decide)

-- k=1, gap 1, width 2
example
    (U V : Submodule K (Stages K (s + 1))) (inc : U ≤ V)
    (T : Stages K (s + 1) →ₗ[K] Stages K (s + 1)) (weak : WeakCausal T)
    (x : Stages K (s + 1)) (E : Fin 2 → Stages K (s + 1))
    (sep : ∀ a, Fintype.linearCombination K E a ∈ U → a = 0)
    (closedT : U ≤ V.comap T) (closedC : U ≤ V.comap (LinearMap.mulLeft K x))
    (clock : ∀ k : Fin 1, ((k.val + 1 : ℕ) : K) • E k.succ =
      LinearMap.mulLeft K x (E k.castSucc))
    (prim : ∀ k : Fin 1, E k.succ - T (E k.castSucc) ∈ V)
    (origin : ∀ v ∈ V, v 0 = 0) (nz : E 0 0 ≠ 0)
    (seed : ((2 : ℕ) : K) • T (E (Fin.last 1)) - LinearMap.mulLeft K x (E (Fin.last 1)) ∈ V)
    (strict : StrictCausal T) :
    finrank K U + 1 ≤ finrank K V :=
  anchored_causal_rank_jump (e := 1) U V inc T weak x E sep closedT closedC clock prim origin nz seed
    (Or.inr ⟨rfl, strict⟩) (by decide)

-- k=2, gap 0, width 10
example
    (U V : Submodule K (Stages K (s + 1))) (inc : U ≤ V)
    (T : Stages K (s + 1) →ₗ[K] Stages K (s + 1)) (weak : WeakCausal T)
    (x : Stages K (s + 1)) (E : Fin 10 → Stages K (s + 1))
    (sep : ∀ a, Fintype.linearCombination K E a ∈ U → a = 0)
    (closedT : U ≤ V.comap T) (closedC : U ≤ V.comap (LinearMap.mulLeft K x))
    (clock : ∀ k : Fin 9, ((k.val + 1 : ℕ) : K) • E k.succ =
      LinearMap.mulLeft K x (E k.castSucc))
    (prim : ∀ k : Fin 9, E k.succ - T (E k.castSucc) ∈ V)
    (origin : ∀ v ∈ V, v 0 = 0) (nz : E 0 0 ≠ 0)
    (seed : ((10 : ℕ) : K) • T (E (Fin.last 9)) - LinearMap.mulLeft K x (E (Fin.last 9)) ∈ V)
    :
    finrank K U + 2 ≤ finrank K V :=
  anchored_causal_rank_jump (e := 0) U V inc T weak x E sep closedT closedC clock prim origin nz seed
    (Or.inl rfl) (by decide)

-- k=2, gap 1, width 7
example
    (U V : Submodule K (Stages K (s + 1))) (inc : U ≤ V)
    (T : Stages K (s + 1) →ₗ[K] Stages K (s + 1)) (weak : WeakCausal T)
    (x : Stages K (s + 1)) (E : Fin 7 → Stages K (s + 1))
    (sep : ∀ a, Fintype.linearCombination K E a ∈ U → a = 0)
    (closedT : U ≤ V.comap T) (closedC : U ≤ V.comap (LinearMap.mulLeft K x))
    (clock : ∀ k : Fin 6, ((k.val + 1 : ℕ) : K) • E k.succ =
      LinearMap.mulLeft K x (E k.castSucc))
    (prim : ∀ k : Fin 6, E k.succ - T (E k.castSucc) ∈ V)
    (origin : ∀ v ∈ V, v 0 = 0) (nz : E 0 0 ≠ 0)
    (seed : ((7 : ℕ) : K) • T (E (Fin.last 6)) - LinearMap.mulLeft K x (E (Fin.last 6)) ∈ V)
    (strict : StrictCausal T) :
    finrank K U + 2 ≤ finrank K V :=
  anchored_causal_rank_jump (e := 1) U V inc T weak x E sep closedT closedC clock prim origin nz seed
    (Or.inr ⟨rfl, strict⟩) (by decide)

-- k=6, gap 0, width 88
example
    (U V : Submodule K (Stages K (s + 1))) (inc : U ≤ V)
    (T : Stages K (s + 1) →ₗ[K] Stages K (s + 1)) (weak : WeakCausal T)
    (x : Stages K (s + 1)) (E : Fin 88 → Stages K (s + 1))
    (sep : ∀ a, Fintype.linearCombination K E a ∈ U → a = 0)
    (closedT : U ≤ V.comap T) (closedC : U ≤ V.comap (LinearMap.mulLeft K x))
    (clock : ∀ k : Fin 87, ((k.val + 1 : ℕ) : K) • E k.succ =
      LinearMap.mulLeft K x (E k.castSucc))
    (prim : ∀ k : Fin 87, E k.succ - T (E k.castSucc) ∈ V)
    (origin : ∀ v ∈ V, v 0 = 0) (nz : E 0 0 ≠ 0)
    (seed : ((88 : ℕ) : K) • T (E (Fin.last 87)) - LinearMap.mulLeft K x (E (Fin.last 87)) ∈ V)
    :
    finrank K U + 6 ≤ finrank K V :=
  anchored_causal_rank_jump (e := 0) U V inc T weak x E sep closedT closedC clock prim origin nz seed
    (Or.inl rfl) (by decide)

-- k=7, gap 0, width 120
example
    (U V : Submodule K (Stages K (s + 1))) (inc : U ≤ V)
    (T : Stages K (s + 1) →ₗ[K] Stages K (s + 1)) (weak : WeakCausal T)
    (x : Stages K (s + 1)) (E : Fin 120 → Stages K (s + 1))
    (sep : ∀ a, Fintype.linearCombination K E a ∈ U → a = 0)
    (closedT : U ≤ V.comap T) (closedC : U ≤ V.comap (LinearMap.mulLeft K x))
    (clock : ∀ k : Fin 119, ((k.val + 1 : ℕ) : K) • E k.succ =
      LinearMap.mulLeft K x (E k.castSucc))
    (prim : ∀ k : Fin 119, E k.succ - T (E k.castSucc) ∈ V)
    (origin : ∀ v ∈ V, v 0 = 0) (nz : E 0 0 ≠ 0)
    (seed : ((120 : ℕ) : K) • T (E (Fin.last 119)) - LinearMap.mulLeft K x (E (Fin.last 119)) ∈ V)
    :
    finrank K U + 7 ≤ finrank K V :=
  anchored_causal_rank_jump (e := 0) U V inc T weak x E sep closedT closedC clock prim origin nz seed
    (Or.inl rfl) (by decide)

-- k=7, gap 1, width 112
example
    (U V : Submodule K (Stages K (s + 1))) (inc : U ≤ V)
    (T : Stages K (s + 1) →ₗ[K] Stages K (s + 1)) (weak : WeakCausal T)
    (x : Stages K (s + 1)) (E : Fin 112 → Stages K (s + 1))
    (sep : ∀ a, Fintype.linearCombination K E a ∈ U → a = 0)
    (closedT : U ≤ V.comap T) (closedC : U ≤ V.comap (LinearMap.mulLeft K x))
    (clock : ∀ k : Fin 111, ((k.val + 1 : ℕ) : K) • E k.succ =
      LinearMap.mulLeft K x (E k.castSucc))
    (prim : ∀ k : Fin 111, E k.succ - T (E k.castSucc) ∈ V)
    (origin : ∀ v ∈ V, v 0 = 0) (nz : E 0 0 ≠ 0)
    (seed : ((112 : ℕ) : K) • T (E (Fin.last 111)) - LinearMap.mulLeft K x (E (Fin.last 111)) ∈ V)
    (strict : StrictCausal T) :
    finrank K U + 7 ≤ finrank K V :=
  anchored_causal_rank_jump (e := 1) U V inc T weak x E sep closedT closedC clock prim origin nz seed
    (Or.inr ⟨rfl, strict⟩) (by decide)

