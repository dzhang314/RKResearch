module

public import RKCert.ReviewedNative.Chronological.AnchoredPrefixRestrictionCoordinates
public import RKCert.ReviewedNative.Chronological.RationalTransferRestriction
public import RKCert.ReviewedNative.Chronological.RationalTransferGauge
import Mathlib.LinearAlgebra.Dimension.Free

public section

/-! # Normalize a prefix and retain the same gauge on the terminal transfer -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix

variable {K : Type*} [Field K]

private theorem chart_read_ker {ι κ V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module K V] (J : V ≃ₗ[K] (κ → K)) (A : (ι → K) →ₗ[K] V) :
    (J.toLinearMap.comp A).toMatrix'.mulVecLin.ker = A.ker := by
  have h : (J.toLinearMap.comp A).toMatrix'.mulVecLin = J.toLinearMap.comp A :=
    LinearMap.ext fun v => LinearMap.toMatrix'_mulVec (J.toLinearMap.comp A) v
  rw [h, LinearMap.ker_comp_of_ker_eq_bot A (LinearMap.ker_eq_bot.mpr J.injective)]

/-- A full, detecting earlier prefix selects a regular right gauge
for the terminal transfer. The identity minor consists of literal
terminal rows lying in that prefix. The terminal basis range stays
the same and the exact conjugated transfer is regular. -/
theorem physicalPrefix_transfer_regular_gauge
    {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β] {n b c : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (tri : ∀ i j, i.val < j.val → M i j = 0)
    (clk : Fin n → K) (W : Submodule K (Fin n → K)) (bc : b ≤ c)
    (detect : Disjoint (prefixPrimitive M W b).ker (prefixErrors W b))
    (J : ((PhysicalPrefix n c → K) ⧸ prefixErrors W c) ≃ₗ[K] (κ → K))
    (a : K) (U : Matrix (PhysicalPrefix n c) β (RatFunc K)) (G : Matrix β β (RatFunc K))
    (full : Function.Injective (U.submatrix (physicalPrefixInclusion bc) id).mulVecLin)
    (unit : IsUnit G) :
    let Q := (J.toLinearMap.comp (prefixErrors W c).mkQ).toMatrix'
    let D := (J.toLinearMap.comp (prefixPrimitive M W c)).toMatrix'
    let T := (J.toLinearMap.comp (prefixClock clk W c)).toMatrix'
    (∀ j, (fun i => U i j) ∈ rationalPencilKernel T D 0) →
    (Q.map (algebraMap K (RatFunc K))) * (U.map (parameterShift a)) * G =
      (T.map (algebraMap K (RatFunc K))) * U →
    ∃ (rows : β ↪ PhysicalPrefix n b) (C : Matrix β β (RatFunc K)),
      let G' := rationalTransferGauge a G C
      IsUnit C ∧ IsUnit G' ∧
        LinearMap.range (U*C).mulVecLin = LinearMap.range U.mulVecLin ∧
        (U*C).submatrix (rows.trans (physicalPrefixInclusion bc)) id = 1 ∧
        (∀ i : PhysicalPrefix n b, ∀ j, ((U*C) ((physicalPrefixInclusion bc) i) j).intDegree ≤ 0) ∧
        (∀ i j, (G' i j).intDegree ≤ 0) ∧
        (∀ j, (fun i => (U*C) i j) ∈ rationalPencilKernel T D 0) ∧
        (Q.map (algebraMap K (RatFunc K))) * ((U*C).map (parameterShift a)) * G' =
          (T.map (algebraMap K (RatFunc K))) * (U*C) := by
  classical
  intro Q D T pencil transfer
  let τ := algebraMap K (RatFunc K)
  let V := U.submatrix (physicalPrefixInclusion bc) id
  let S := ((PhysicalPrefix n b → K) ⧸ prefixErrors W b)
  let J' := (Module.finBasis K S).equivFun
  let P := (physicalPrefixRestriction (K := K) (n := n) bc).toMatrix'
  let L := ((J'.toLinearMap.comp (prefixQuotientRestriction W bc)).comp J.symm.toLinearMap).toMatrix'
  let Q' := (J'.toLinearMap.comp (prefixErrors W b).mkQ).toMatrix'
  let D' := (J'.toLinearMap.comp (prefixPrimitive M W b)).toMatrix'
  let T' := (J'.toLinearMap.comp (prefixClock clk W b)).toMatrix'
  have comm : Q'*P=L*Q ∧ D'*P=L*D ∧ T'*P=L*T :=
    prefixReads_restrict_matrix M tri clk W bc J J'
  have pMat : (T.map τ)*U = (RatFunc.X : RatFunc K) • ((D.map τ)*U) := by
    simpa only [map_zero, add_zero] using (rationalPencil_columns_iff_matrix T D 0 U).mp pencil
  have rowsV : P.map τ * U = V := physicalPrefixRestriction_map_mul τ bc U
  obtain ⟨p,step⟩ :=
    rationalTransfer_restrict Q T D Q' T' D' P L comm.1 comm.2.2 comm.2.1
      a RatFunc.X U G pMat transfer
  rw [rowsV] at p step
  have member : ∀ j, (fun i => V i j) ∈ rationalPencilKernel T' D' 0 := by
    apply (rationalPencil_columns_iff_matrix T' D' 0 V).mpr
    simpa only [map_zero, add_zero] using p
  have joint : Disjoint D'.mulVecLin.ker Q'.mulVecLin.ker := by
    change Disjoint (J'.toLinearMap.comp (prefixPrimitive M W b)).toMatrix'.mulVecLin.ker
      (J'.toLinearMap.comp (prefixErrors W b).mkQ).toMatrix'.mulVecLin.ker
    rw [chart_read_ker, chart_read_ker, Submodule.ker_mkQ]
    exact detect
  obtain ⟨rows,C,unitC,pivot,regU,regG⟩ :=
    exists_exact_regular_rational_gauge Q' T' D' joint a V G full unit member step
  obtain ⟨unitG,transG⟩ := rationalTransfer_gauge a (Q.map τ) (T.map τ) U G C unitC unit transfer
  have sameRange : LinearMap.range (U*C).mulVecLin = LinearMap.range U.mulVecLin := by
    have onto : Function.Surjective C.mulVecLin := Matrix.mulVec_surjective_iff_isUnit.mpr unitC
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp, LinearMap.range_eq_top.mpr onto,
      Submodule.map_top]
  refine ⟨rows, C, unitC, unitG, sameRange, pivot, regU, regG, ?_, transG⟩
  apply (rationalPencil_columns_iff_matrix T D 0 (U*C)).mpr
  rw [map_zero, add_zero, ← Matrix.mul_assoc, pMat, Matrix.smul_mul, Matrix.mul_assoc]

end RKResearch.Certified.Graded.Chronological
