module

public import RKCert.ReviewedNative.Chronological.RationalBasisNormalization
public import RKCert.ReviewedNative.Chronological.RationalPencilDegree

public section

/-! # Regular coordinates for an invertible rational transfer

Normalize the input basis through an injective observing prefix.
The transfer is changed by the shifted gauge. The jointly detecting
constant reads force its new entries to be regular at infinity. -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix
open scoped BigOperators

variable {K ι κ β : Type*} [Field K] [Fintype ι] [Fintype κ] [Fintype β] [DecidableEq β]

omit [Fintype ι] [DecidableEq β] in
private theorem columns_mul_mem (S : Submodule (RatFunc K) (ι → RatFunc K))
    (U : Matrix ι β (RatFunc K)) (G : Matrix β β (RatFunc K))
    (cols : ∀ j, (fun i => U i j) ∈ S) (j : β) :
    (fun i => (U*G) i j) ∈ S := by
  classical
  have column : (fun i => (U*G) i j) = ∑ k, G k j • (fun i => U i k) := by
    funext i
    simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  rw [column]
  exact S.sum_mem (fun k _ => S.smul_mem _ (cols k))

/-- An invertible rational transfer with a full-column basis admits
an invertible gauge making both the basis and the transfer entries
regular at infinity, provided the leading primitive read and the
observation jointly detect the constant state. The pencil and
transfer equations survive the gauge change, and the basis has a
literal identity pivot minor. -/
theorem exists_regular_rational_transfer_at_infinity
    (Q T D : Matrix κ ι K) (detect : Disjoint D.mulVecLin.ker Q.mulVecLin.ker)
    (a : K) (U : Matrix ι β (RatFunc K)) (G : Matrix β β (RatFunc K))
    (full : Function.Injective U.mulVecLin) (unitG : IsUnit G)
    (pencil : ∀ j, (fun i => U i j) ∈ rationalPencilKernel T D 0)
    (transfer : (Q.map (algebraMap K (RatFunc K))) * (U.map (parameterShift a)) * G =
      (T.map (algebraMap K (RatFunc K))) * U) :
    ∃ (rows : β ↪ ι) (C G' : Matrix β β (RatFunc K)), IsUnit C ∧ IsUnit G' ∧
      (U*C).submatrix rows id = 1 ∧
      (∀ i j, ((U*C) i j).intDegree ≤ 0) ∧
      (∀ j, (fun i => (U*C) i j) ∈ rationalPencilKernel T D 0) ∧
      (Q.map (algebraMap K (RatFunc K))) * ((U*C).map (parameterShift a)) * G' =
        (T.map (algebraMap K (RatFunc K))) * (U*C) ∧
      ∀ i j, (G' i j).intDegree ≤ 0 := by
  classical
  obtain ⟨rows, C, unitC, pivot, regU⟩ := exists_regular_rational_basis_at_infinity U full
  let σ := (parameterShift a).toRingHom
  let q := Q.map (algebraMap K (RatFunc K))
  let t := T.map (algebraMap K (RatFunc K))
  let G' := (C.map σ)⁻¹ * G * C
  have unitShiftC : IsUnit (C.map σ) := unitC.map σ.mapMatrix
  have unitG' : IsUnit G' :=
    ((Matrix.isUnit_nonsing_inv_iff.mpr unitShiftC).mul unitG).mul unitC
  have trans' : q * ((U*C).map σ) * G' = t * (U*C) := by
    change q * (U.map σ) * G = t*U at transfer
    calc
      q * ((U*C).map σ) * G' = q * (U.map σ) * (C.map σ * (C.map σ)⁻¹) * G * C := by
        rw [Matrix.map_mul]
        simp only [G', Matrix.mul_assoc]
      _ = t * (U*C) := by
        rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp unitShiftC), Matrix.mul_one,
          transfer, Matrix.mul_assoc]
  have pencilC := columns_mul_mem (rationalPencilKernel T D 0) U C pencil
  have shiftC (j : β) : (fun i => ((U*C).map σ) i j) ∈ rationalPencilKernel T D a := by
    have eq := map_rationalPencilKernel T D a 0
    rw [add_zero] at eq
    rw [← eq]
    refine ⟨_, pencilC j, ?_⟩
    funext i
    rw [parameterShiftVec_apply]
    rfl
  let V := ((U*C).map σ)*G'
  have shiftV := columns_mul_mem (rationalPencilKernel T D a) ((U*C).map σ) G' shiftC
  have shiftPivot : (((U*C).map σ).submatrix rows id) = 1 := by
    change ((U*C).submatrix rows id).map σ = 1
    rw [pivot, Matrix.map_one _ (map_zero _) (map_one _)]
  have Vpivot : V.submatrix rows id = G' := by
    change (((U*C).map σ).submatrix rows id) * G' = G'
    rw [shiftPivot, one_mul]
  refine ⟨rows, C, G', unitC, unitG', pivot, regU, pencilC, trans', ?_⟩
  intro i j
  have obs : rationalRead Q (fun k => V k j) = rationalRead T (fun k => (U*C) k j) := by
    funext k
    change (q * V) k j = (t * (U*C)) k j
    simpa only [V, ← Matrix.mul_assoc] using congrArg (fun M => M k j) trans'
  have bound : ∀ k, (rationalRead Q (fun l => V l j) k).intDegree ≤ 0 := by
    rw [obs]
    exact rationalRead_intDegree_le T _ le_rfl (fun l => regU l j)
  have h := rationalPencil_intDegree_le_of_read T D Q detect a _ (shiftV j) le_rfl bound (rows i)
  have eq : V (rows i) j = G' i j := congrArg (fun M => M i j) Vpivot
  change (V (rows i) j).intDegree ≤ 0 at h
  rwa [eq] at h

end RKResearch.Certified.Graded.Chronological
