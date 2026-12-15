module

public import RKCert.ReviewedNative.Chronological.TranslatedChainStarts
public import RKCert.ReviewedNative.Chronological.ShiftedChainPencil

public section

/-! # Decode the guarded pencil in the rational field. -/

namespace RKResearch.Certified.Graded.Chronological

open Polynomial Matrix

variable {K ι κ η : Type*} [Field K] [Fintype ι] {t : ℕ}

variable [DecidableEq ι]
  (P T D : (ι → K) →ₗ[K] (κ → K)) (G : (ι → K) →ₗ[K] (η → K))

/-- The rational kernel of the existing guarded polynomial matrix
is read by the consecutive offset pencil equations and the unchanged
constant shift and guard equations. -/
theorem shiftedChainPencil_rational_iff (r : Fin (t+1) → ι → RatFunc K) :
    (fun j : Fin (t+1) × ι => r j.1 j.2) ∈
      ((shiftedChainPencil (t := t) P T D G).map (algebraMap (Polynomial K) (RatFunc K))).mulVecLin.ker ↔
    (∀ i : Fin (t+1), r i ∈ rationalPencilKernel T.toMatrix' D.toMatrix' (i.val : K)) ∧
      (∀ i : Fin t, rationalRead P.toMatrix' (r i.succ) = rationalRead T.toMatrix' (r i.castSucc)) ∧
      rationalRead G.toMatrix' (r 0) = 0 := by
  let φ := algebraMap K (RatFunc K)
  let P' := rationalRead P.toMatrix'
  let T' := rationalRead T.toMatrix'
  let D' := rationalRead D.toMatrix'
  let G' := rationalRead G.toMatrix'
  let A := shiftedChainPencil (t := t) P T D G
  have eq : A.map (algebraMap (Polynomial K) (RatFunc K)) =
      (shiftedChainPencil (t := t) P' T' D' G').map (evalRingHom RatFunc.X) := by
    rw [show shiftedChainPencil (t := t) P' T' D' G' = A.map (Polynomial.mapRingHom φ) from
      (shiftedChainPencil_map_field P T D G φ).symm]
    ext i j
    change algebraMap (Polynomial K) (RatFunc K) (A i j) = ((A i j).map φ).eval RatFunc.X
    rw [eval_map_algebraMap, RatFunc.aeval_X_left_eq_algebraMap]
  change (fun j : Fin (t+1) × ι => r j.1 j.2) ∈
    (A.map (algebraMap (Polynomial K) (RatFunc K))).mulVecLin.ker ↔ _
  rw [eq, shiftedChainPencil_sample_iff]
  have shift_eq : chainShiftRows P' T' t r = 0 ↔ ∀ i : Fin t, P' (r i.succ) = T' (r i.castSucc) := by
    constructor
    · intro h i
      exact sub_eq_zero.mp (congrFun h i)
    · intro h
      funext i
      exact sub_eq_zero.mpr (h i)
  simp only [shift_eq, mem_rationalPencilKernel, map_natCast]
  rfl

end RKResearch.Certified.Graded.Chronological
