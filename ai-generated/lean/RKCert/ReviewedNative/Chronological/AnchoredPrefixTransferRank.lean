module

public import RKCert.ReviewedNative.Chronological.AnchoredAdjacentPrefix
public import RKCert.ReviewedNative.Chronological.AnchoredPrefixRestrictionCoordinates
public import RKCert.ReviewedNative.Chronological.RationalTransferRestriction
import Mathlib.LinearAlgebra.Dimension.Free

public section

/-! # Descend a full rational transfer basis to its normalization prefix -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix

variable {K : Type*} [Field K]

private theorem chart_ker {ι κ V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module K V] (J : V ≃ₗ[K] (κ → K)) (A : (ι → K) →ₗ[K] V) :
    (J.toLinearMap.comp A).toMatrix'.mulVecLin.ker = A.ker := by
  have h : (J.toLinearMap.comp A).toMatrix'.mulVecLin = J.toLinearMap.comp A :=
    LinearMap.ext fun v => LinearMap.toMatrix'_mulVec (J.toLinearMap.comp A) v
  rw [h, LinearMap.ker_comp_of_ker_eq_bot A (LinearMap.ker_eq_bot.mpr J.injective)]

/-- A full invertible pencil transfer remains full on an earlier
physical prefix when primitive error visibility persists on the
intervening cuts. The exact quotient coordinates may change at
each cut, but the shift and matrix G stay fixed. -/
theorem physicalPrefix_transfer_rank_retained
    {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β] {n b c : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (tri : ∀ i j, i.val < j.val → M i j = 0)
    (clk : Fin n → K) (W : Submodule K (Fin n → K)) (bc : b ≤ c)
    (positive : 0 < b) (valid : c ≤ n)
    (detect : ∀ i, b ≤ i → i ≤ c →
      Disjoint (prefixPrimitive M W i).ker (prefixErrors W i))
    (J : ((PhysicalPrefix n c → K) ⧸ prefixErrors W c) ≃ₗ[K] (κ → K))
    (U : Matrix (PhysicalPrefix n c) β (RatFunc K)) (G : Matrix β β (RatFunc K))
    (full : Function.Injective U.mulVecLin) (unit : IsUnit G) :
    let Q := (J.toLinearMap.comp (prefixErrors W c).mkQ).toMatrix'
    let D := (J.toLinearMap.comp (prefixPrimitive M W c)).toMatrix'
    let T := (J.toLinearMap.comp (prefixClock clk W c)).toMatrix'
    (T.map (algebraMap K (RatFunc K)))*U = (RatFunc.X : RatFunc K) • ((D.map (algebraMap K (RatFunc K)))*U) →
    (Q.map (algebraMap K (RatFunc K)))*(U.map (parameterShift (1:K)))*G =
      (T.map (algebraMap K (RatFunc K)))*U →
    Function.Injective (U.submatrix (physicalPrefixInclusion bc) id).mulVecLin := by
  classical
  intro Q D T pencil transfer
  let F := RatFunc K
  let τ := algebraMap K F
  let V (i : ℕ) (ic : i ≤ c) := U.submatrix (physicalPrefixInclusion ic) id
  let PropAt (i : ℕ) (ic : i ≤ c) := b ≤ i → Function.Injective (V i ic).mulVecLin
  refine (Nat.decreasingInduction (motive := PropAt) ?_ ?_ bc) le_rfl
  · intro k kc ih bk
    let i := k+1
    have ic : i ≤ c := kc
    let S := ((PhysicalPrefix n i → K) ⧸ prefixErrors W i)
    let J' := (Module.finBasis K S).equivFun
    let P := (physicalPrefixRestriction (K := K) (n := n) ic).toMatrix'
    let L := ((J'.toLinearMap.comp (prefixQuotientRestriction W ic)).comp J.symm.toLinearMap).toMatrix'
    let Q' := (J'.toLinearMap.comp (prefixErrors W i).mkQ).toMatrix'
    let D' := (J'.toLinearMap.comp (prefixPrimitive M W i)).toMatrix'
    let T' := (J'.toLinearMap.comp (prefixClock clk W i)).toMatrix'
    have comm : Q'*P=L*Q ∧ D'*P=L*D ∧ T'*P=L*T :=
      prefixReads_restrict_matrix M tri clk W ic J J'
    have rows : P.map τ * U = V i ic := physicalPrefixRestriction_map_mul τ ic U
    obtain ⟨p,step⟩ :=
      rationalTransfer_restrict Q T D Q' T' D' P L comm.1 comm.2.2 comm.2.1
        1 RatFunc.X U G pencil transfer
    rw [rows] at p step
    have member : ∀ x, (V i ic).mulVecLin x ∈ rationalPencilKernel T' D' 0 := by
      intro x
      apply (mem_rationalPencilKernel T' D' 0 _).mpr
      rw [map_zero, add_zero]
      have h := congrArg (fun N => N.mulVec x) p
      simp only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] at h
      exact h
    have joint : Disjoint D'.mulVecLin.ker Q'.mulVecLin.ker := by
      change Disjoint (J'.toLinearMap.comp (prefixPrimitive M W i)).toMatrix'.mulVecLin.ker
        (J'.toLinearMap.comp (prefixErrors W i).mkQ).toMatrix'.mulVecLin.ker
      rw [chart_ker, chart_ker, Submodule.ker_mkQ]
      exact detect i (bk.trans (Nat.le_succ _)) ic
    have clock := rationalTransfer_clock_read_injective Q' T' D' 1 (V i ic) G
      joint (ih (bk.trans (Nat.le_succ _))) unit member step
    exact physicalPrefix_delete_last_injective (positive.trans_le bk) (kc.trans_le valid)
      T' D' 0 (V i ic) member clock
  · intro _
    exact full

end RKResearch.Certified.Graded.Chronological
