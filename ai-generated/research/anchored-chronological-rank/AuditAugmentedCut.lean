module

import RKCert.ReviewedNative.Chronological.AugmentedCut
import Mathlib.Data.Fintype.Fin
import Lean.Elab.Tactic.Omega

open Module RKResearch.Certified.Graded.Chronological

variable {K : Type*} [Field K]

-- An abstract readout need not be a coordinate projection.
example {E F P Q : Type*}
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]
    [FiniteDimensional K E] [FiniteDimensional K P]
    (B : E →ₗ[K] F) (T : F →ₗ[K] E) (S : Submodule K F)
    (p : F →ₗ[K] P) (q : E →ₗ[K] Q)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (locality : ∀ x, q x = 0 → p (B x) = 0) (res : ∀ y, y - B (T y) ∈ S) :
    finrank K (((LinearMap.ker p).map T).map q ⊔ (S.comap B).map q : Submodule K Q) +
      finrank K P = finrank K (S.map p) + finrank K Q :=
  augmented_cut_finrank B T S p q hp hq locality res

-- Gap 0 is weak, gap 1 is strict, and empty prefixes or suffixes are allowed.
example {n a e : ℕ} (ha : a ≤ n) (he : e ≤ a)
    (B T : Matrix (Fin n) (Fin n) K) (S : Submodule K (Fin n → K))
    (tri : ∀ i j : Fin n, i.val < j.val + e → B i j = 0)
    (res : ∀ y, y - B.mulVecLin (T.mulVecLin y) ∈ S) :
    finrank K (LinearMap.range (T.toBlock (fun i => i.val < a-e)
      (fun i => ¬ i.val < a)).mulVecLin ⊔ (S.comap B.mulVecLin).map
        (cutRows K (fun i : Fin n => i.val < a-e)) : Submodule K ({i : Fin n // i.val < a-e} → K)) +
      e = finrank K (S.map (cutRows K (fun i : Fin n => i.val < a))) := by
  have h := augmented_cut_of_support B T S (fun i => i.val < a) (fun i => i.val < a-e)
    (fun i j hi hj => tri i j (by omega)) res
  simp only [Fintype.card_subtype, Fin.card_filter_val_lt] at h
  omega

#print axioms comap_sup_of_right_inverse_mod
#print axioms augmented_cut_finrank
#print axioms cutRows_map_ker_eq_range
#print axioms augmented_cut_of_support
