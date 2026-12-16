module

public import RKCert.ReviewedNative.Chronological.RationalTransferNormalization
public import RKCert.ReviewedNative.Chronological.RationalPrefixRank

public section

/-! # The exact normalizing gauge of a rational transfer

The same gauge chosen on an earlier prefix can be used on the
terminal transfer. On the detecting prefix the new transfer is
unique, so its regularity belongs to the exact conjugated matrix. -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix

variable {K ι κ β : Type*} [Field K] [Fintype ι] [Fintype β] [DecidableEq β]

/-- Changing U to U*C changes G to σ(C)⁻¹ G C. -/
@[expose] noncomputable def rationalTransferGauge (a : K)
    (G C : Matrix β β (RatFunc K)) : Matrix β β (RatFunc K) :=
  (C.map (parameterShift a))⁻¹ * G * C

/-- The exact right gauge preserves the transfer, independently
of which ambient rows are used to check its equation. -/
theorem rationalTransfer_gauge
    (a : K) (Q T : Matrix κ ι (RatFunc K)) (U : Matrix ι β (RatFunc K))
    (G C : Matrix β β (RatFunc K)) (unitC : IsUnit C) (unitG : IsUnit G)
    (transfer : Q * (U.map (parameterShift a)) * G = T * U) :
    IsUnit (rationalTransferGauge a G C) ∧
      Q * ((U*C).map (parameterShift a)) * rationalTransferGauge a G C = T * (U*C) := by
  let σ := (parameterShift a).toRingHom
  have unitShiftC : IsUnit (C.map σ) := unitC.map σ.mapMatrix
  refine ⟨((Matrix.isUnit_nonsing_inv_iff.mpr unitShiftC).mul unitG).mul unitC, ?_⟩
  change Q * (U.map σ) * G = T * U at transfer
  change Q * ((U*C).map σ) * ((C.map σ)⁻¹ * G * C) = T * (U*C)
  calc
    _ = Q * (U.map σ) * (C.map σ * (C.map σ)⁻¹) * G * C := by
      rw [Matrix.map_mul]
      simp only [Matrix.mul_assoc]
    _ = T * (U*C) := by
      rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp unitShiftC),
        Matrix.mul_one, transfer, Matrix.mul_assoc]

omit [DecidableEq β] [Fintype β] in
/-- Columnwise affine primitive membership is the matrix pencil equation. -/
theorem rationalPencil_columns_iff_matrix (T D : Matrix κ ι K)
    (a : K) (U : Matrix ι β (RatFunc K)) :
    (∀ j, (fun i => U i j) ∈ rationalPencilKernel T D a) ↔
      (T.map (algebraMap K (RatFunc K))) * U =
        (RatFunc.X + algebraMap K (RatFunc K) a) • ((D.map (algebraMap K (RatFunc K))) * U) := by
  constructor
  · intro h
    ext i j
    exact congrFun ((mem_rationalPencilKernel T D a _).mp (h j)) i
  · intro h j
    apply (mem_rationalPencilKernel T D a _).mpr
    funext i
    exact congrArg (fun M => M i j) h

omit [DecidableEq β] in
/-- A matrix solution acts into the affine pencil on every vector. -/
theorem rationalPencil_apply_of_matrix (T D : Matrix κ ι K) (a : K)
    (U : Matrix ι β (RatFunc K))
    (h : (T.map (algebraMap K (RatFunc K))) * U =
      (RatFunc.X + algebraMap K (RatFunc K) a) • ((D.map (algebraMap K (RatFunc K))) * U)) :
    ∀ x, U.mulVecLin x ∈ rationalPencilKernel T D a := by
  intro x
  apply (mem_rationalPencilKernel T D a _).mpr
  have e := congrArg (fun M => M.mulVec x) h
  simp only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] at e
  exact e

omit [DecidableEq β] in
private theorem cancel_matrix_left (A : Matrix κ β (RatFunc K))
    (inj : Function.Injective A.mulVecLin) {B C : Matrix β β (RatFunc K)}
    (eq : A*B = A*C) : B = C := by
  ext i j
  have e : A.mulVecLin (fun k => B k j) = A.mulVecLin (fun k => C k j) := by
    funext k
    exact congrArg (fun M => M k j) eq
  exact congrFun (inj e) i

/-- A detecting full prefix has a regular identity-minor gauge.
The transfer matrix certified regular here is literally the
conjugated gauge, so it can be threaded to a larger prefix. -/
theorem exists_exact_regular_rational_gauge [Fintype κ]
    (Q T D : Matrix κ ι K) (detect : Disjoint D.mulVecLin.ker Q.mulVecLin.ker)
    (a : K) (U : Matrix ι β (RatFunc K)) (G : Matrix β β (RatFunc K))
    (full : Function.Injective U.mulVecLin) (unitG : IsUnit G)
    (pencil : ∀ j, (fun i => U i j) ∈ rationalPencilKernel T D 0)
    (transfer : (Q.map (algebraMap K (RatFunc K))) * (U.map (parameterShift a)) * G =
      (T.map (algebraMap K (RatFunc K))) * U) :
    ∃ (rows : β ↪ ι) (C : Matrix β β (RatFunc K)), IsUnit C ∧
      (U*C).submatrix rows id = 1 ∧ (∀ i j, ((U*C) i j).intDegree ≤ 0) ∧
      ∀ i j, (rationalTransferGauge a G C i j).intDegree ≤ 0 := by
  obtain ⟨rows, C, H, unitC, unitH, pivot, regU, penC, transC, regH⟩ :=
    exists_regular_rational_transfer_at_infinity Q T D detect a U G full unitG pencil transfer
  let q := Q.map (algebraMap K (RatFunc K))
  let t := T.map (algebraMap K (RatFunc K))
  let A := q * ((U*C).map (parameterShift a))
  have fullC : Function.Injective (U*C).mulVecLin := by
    rw [Matrix.mulVecLin_mul]
    exact full.comp (Matrix.mulVec_injective_iff_isUnit.mpr unitC)
  have clockC := rationalTransfer_clock_read_injective Q T D a (U*C) H detect fullC unitH
    (rationalPencil_apply_of_matrix T D 0 _ ((rationalPencil_columns_iff_matrix T D 0 _).mp penC))
    transC
  have fullAH : Function.Injective (A*H).mulVecLin := by
    have eq : A*H = t*(U*C) := transC
    rw [eq, Matrix.mulVecLin_mul]
    exact clockC
  have fullA : Function.Injective A.mulVecLin := by
    have onto : Function.Surjective H.mulVecLin := Matrix.mulVec_surjective_iff_isUnit.mpr unitH
    intro x y eq
    obtain ⟨x,rfl⟩ := onto x
    obtain ⟨y,rfl⟩ := onto y
    have e : (A*H).mulVecLin x = (A*H).mulVecLin y := by
      simpa only [Matrix.mulVecLin_mul, LinearMap.comp_apply] using eq
    exact congrArg H.mulVecLin (fullAH e)
  have transG := (rationalTransfer_gauge a q t U G C unitC unitG transfer).2
  have e : H = rationalTransferGauge a G C :=
    cancel_matrix_left A fullA (transC.trans transG.symm)
  exact ⟨rows, C, unitC, pivot, regU, e ▸ regH⟩

end RKResearch.Certified.Graded.Chronological
