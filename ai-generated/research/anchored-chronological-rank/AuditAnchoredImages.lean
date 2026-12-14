module

import RKCert.ReviewedNative.Chronological.AugmentedCut
import RKCert.ReviewedNative.Chronological.BandRank
import Mathlib.Data.Fintype.Fin
import Lean.Elab.Tactic.Omega

open Module RKResearch.Certified.Graded.Chronological
open scoped Matrix

variable {K : Type*} [Field K] {s d : ℕ}

/-- Use the same witness for the displacement image, its nonzero first
projection, and the whole family of weak or strict augmented cuts. -/
private theorem anchored_common_space
    (U V : Submodule K (Stages K (s + 1))) (inc : U ≤ V)
    (T : Stages K (s + 1) →ₗ[K] Stages K (s + 1)) (weak : WeakCausal T)
    (x : Stages K (s + 1)) (E : Fin (d + 1) → Stages K (s + 1))
    (sep : ∀ a, Fintype.linearCombination K E a ∈ U → a = 0)
    (closedT : U ≤ V.comap T) (closedC : U ≤ V.comap (LinearMap.mulLeft K x))
    (clock : ∀ k : Fin d, ((k.val + 1 : ℕ) : K) • E k.succ =
      LinearMap.mulLeft K x (E k.castSucc))
    (prim : ∀ k : Fin d, E k.succ - T (E k.castSucc) ∈ V)
    (origin : ∀ v ∈ V, v 0 = 0) (nz : E 0 0 ≠ 0)
    (seed : ((d+1 : ℕ) : K) • T (E (Fin.last d)) - LinearMap.mulLeft K x (E (Fin.last d)) ∈ V) :
    ∃ P : ResidualBand K d (finrank K V - finrank K U),
      let H := P.primitiveSpace.comap P.primitiveMatrix.mulVecLin
      LinearMap.range (1 + P.clockMatrix * P.bandTransport -
        P.bandTransport * P.clockMatrix).mulVecLin ≤ P.W ⊔ H ∧
      (∃ u ∈ H, u 0 = 1) ∧
      ∀ e a : ℕ, (e = 0 ∨ e = 1 ∧ StrictCausal T) → e ≤ a → a ≤ d+1 →
        finrank K (LinearMap.range (P.bandTransport.toBlock (fun i => i.val < a-e)
          (fun i => ¬ i.val < a)).mulVecLin ⊔ H.map (cutRows K (fun i : Fin (d+1) => i.val < a-e)) :
          Submodule K ({i : Fin (d+1) // i.val < a-e} → K)) + e ≤
            finrank K V - finrank K U + 1 := by
  obtain ⟨P, lower, strict, first, last⟩ := causal_residualBand_exists U V inc T weak x E sep
    closedT closedC clock prim
  have image := P.bandDisplacement_range (last seed)
  have zero := (first (fun u hu => origin u (inc hu)) nz).2 origin
  refine ⟨P, image, ?_, ?_⟩
  · obtain ⟨w, hw, u, hu, e⟩ := Submodule.mem_sup.mp
      (image (LinearMap.mem_range_self _ (Pi.single 0 1)))
    refine ⟨u, hu, ?_⟩
    have h := congrFun e 0
    rw [Pi.add_apply, zero w hw, zero_add, Matrix.mulVecLin_apply,
      Matrix.mulVec_single_one, Matrix.col_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.one_apply_eq, ResidualBand.clockMatrix, Matrix.diagonal_mul,
      Matrix.mul_diagonal, mul_comm, add_sub_cancel_right] at h
    exact h
  · intro e a gap he ha
    have support (i j : Fin (d+1)) (hi : i.val < a) (hj : ¬ j.val < a-e) :
        P.primitiveMatrix i j = 0 := by
      rcases gap with rfl | ⟨rfl, h⟩
      · exact lower i j (by omega)
      · exact strict h i j (by omega)
    have h := augmented_cut_of_support P.primitiveMatrix P.bandTransport P.primitiveSpace
      (fun i => i.val < a) (fun i => i.val < a-e) support P.bandPrimitive_mem
    simp only [Fintype.card_subtype, Fin.card_filter_val_lt] at h
    have rank := (Submodule.finrank_map_le (cutRows K (fun i : Fin (d+1) => i.val < a))
      P.primitiveSpace).trans P.primitiveSpace_rank
    omega

#print axioms anchored_common_space
#print axioms causal_residualBand_exists
#print axioms compressedBand_exists
#print axioms weak_residualBand_exists
#print axioms ResidualBand.bandPrimitive_range
#print axioms ResidualBand.bandDisplacement_range
#print axioms CompressedBand.bandPrimitive_rank
#print axioms CompressedBand.bandDisplacement_rank
