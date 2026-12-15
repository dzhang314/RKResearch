module

public import RKCert.ReviewedNative.Chronological.RationalPencilDegree
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

public section

/-! # A single-row restriction cannot lose live pencil rank -/

namespace RKResearch.Certified.Graded.Chronological

variable {K ι κ β : Type*} [Field K] [Fintype ι]

/-- A constant vector in a rational affine pencil kernel is already
annihilated by the constant clock read. This needs no special
coordinate or nonzero diagonal condition. -/
theorem rationalPencil_constant_clock_zero (T D : Matrix κ ι K) (a : K)
    (u : ι → K) (h : (algebraMap K (RatFunc K) ∘ u) ∈ rationalPencilKernel T D a) :
    rationalRead T (algebraMap K (RatFunc K) ∘ u) = 0 := by
  let e := algebraMap K (RatFunc K) ∘ u
  let z : RatFunc K := RatFunc.X + algebraMap K (RatFunc K) a
  have zdegree : z.intDegree = 1 := by
    have hz : parameterShift a (RatFunc.X : RatFunc K) = z := parameterShift_X a
    rw [← hz, parameterShift_intDegree, RatFunc.intDegree_X]
  have z0 : z ≠ 0 := by
    intro hz
    simp [hz] at zdegree
  funext i
  have eq : rationalRead T e i = z * rationalRead D e i :=
    congrFun ((mem_rationalPencilKernel T D a e).mp h) i
  by_cases dz : rationalRead D e i = 0
  · rw [eq, dz, mul_zero]
    rfl
  have tc : rationalRead T e i = RatFunc.C (T.mulVecLin u i) :=
    (RingHom.map_mulVec (algebraMap K (RatFunc K)) T u i).symm
  have dc : rationalRead D e i = RatFunc.C (D.mulVecLin u i) :=
    (RingHom.map_mulVec (algebraMap K (RatFunc K)) D u i).symm
  have contra := congrArg RatFunc.intDegree eq
  rw [RatFunc.intDegree_mul z0 dz, tc, dc, RatFunc.intDegree_C,
    RatFunc.intDegree_C, zdegree, add_zero] at contra
  exact (by decide : (0 : ℤ) ≠ 1) contra |>.elim

/-- If the clock read of the full basis is injective, deleting a
single physical row retains full column rank. A lost rank would
give a multiple of a constant axis in the pencil, hence an
invisible direction for the clock read. -/
theorem rationalPencil_delete_row_injective [DecidableEq ι] [Fintype β]
    (T D : Matrix κ ι K) (a : K) (U : Matrix ι β (RatFunc K)) (row : ι)
    (pencil : ∀ x, U.mulVecLin x ∈ rationalPencilKernel T D a)
    (live : Function.Injective ((rationalRead T).comp U.mulVecLin)) :
    Function.Injective (U.submatrix (Subtype.val : {i : ι // i ≠ row} → ι) id).mulVecLin := by
  classical
  let V := (U.submatrix (Subtype.val : {i : ι // i ≠ row} → ι) id).mulVecLin
  apply LinearMap.ker_eq_bot.mp
  change V.ker = ⊥
  apply le_antisymm _ bot_le
  intro x hx
  have off (i : ι) (hne : i ≠ row) : U.mulVecLin x i = 0 :=
    congrFun (LinearMap.mem_ker.mp hx) ⟨i,hne⟩
  let α := U.mulVecLin x row
  let w : ι → K := Pi.single row 1
  let e := algebraMap K (RatFunc K) ∘ w
  have axis : U.mulVecLin x = α • e := by
    funext i
    by_cases hi : i = row
    · subst i
      change α = α * algebraMap K (RatFunc K) (w row)
      simp [w]
    · change U.mulVecLin x i = α * algebraMap K (RatFunc K) (w i)
      simp [w, hi, off i hi]
  have killed : rationalRead T (U.mulVecLin x) = 0 := by
    by_cases az : α = 0
    · rw [axis, az, zero_smul, map_zero]
    have p : α • e ∈ rationalPencilKernel T D a := axis ▸ pencil x
    have eP := (rationalPencilKernel T D a).smul_mem α⁻¹ p
    rw [smul_smul, inv_mul_cancel₀ az, one_smul] at eP
    rw [axis, map_smul, rationalPencil_constant_clock_zero T D a w eP, smul_zero]
  rw [Submodule.mem_bot]
  apply live
  change rationalRead T (U.mulVecLin x) = rationalRead T (U.mulVecLin 0)
  rwa [map_zero, map_zero]

/-- The clock read is injective on a full moving basis: the
transfer is invertible and the quotient read observes the
shifted pencil kernel. Thus the single-row restriction lemma
applies to any prefix carrying the same transfer equation. -/
theorem rationalTransfer_clock_read_injective [Fintype κ] [Fintype β] [DecidableEq β]
    (Q T D : Matrix κ ι K) (a : K) (U : Matrix ι β (RatFunc K)) (G : Matrix β β (RatFunc K))
    (visible : Disjoint D.mulVecLin.ker Q.mulVecLin.ker)
    (full : Function.Injective U.mulVecLin) (unit : IsUnit G)
    (pencil : ∀ x, U.mulVecLin x ∈ rationalPencilKernel T D 0)
    (transfer : (Q.map (algebraMap K (RatFunc K))) * (U.map (parameterShift a)) * G =
        (T.map (algebraMap K (RatFunc K))) * U) :
    Function.Injective ((rationalRead T).comp U.mulVecLin) := by
  let σ := (parameterShift a).toRingHom
  let V := U.map σ
  have equiv (u : β → RatFunc K) :
      V.mulVecLin (parameterShiftVec β a u) =
        parameterShiftVec ι a (U.mulVecLin u) := by
    funext i
    have e : parameterShiftVec β a u = σ ∘ u := funext fun j => parameterShiftVec_apply a u j
    rw [e, parameterShiftVec_apply]
    exact (RingHom.map_mulVec σ U u i).symm
  have invert (u : β → RatFunc K) :
      parameterShiftVec β a (parameterShiftVec β (-a) u) = u := by
    rw [parameterShiftVec_add, add_neg_cancel, parameterShiftVec_zero]
  have shiftInj : Function.Injective (parameterShiftVec ι a) := by
    intro x y eq
    funext i
    apply (parameterShift a).injective
    simpa only [parameterShiftVec_apply] using congrFun eq i
  have fullV : Function.Injective V.mulVecLin := by
    intro x y eq
    have shifted :
        parameterShiftVec ι a (U.mulVecLin (parameterShiftVec β (-a) x)) =
        parameterShiftVec ι a (U.mulVecLin (parameterShiftVec β (-a) y)) := by
      rw [← equiv, ← equiv, invert, invert, eq]
    have recover := congrArg (parameterShiftVec β a) (full (shiftInj shifted))
    rwa [invert, invert] at recover
  have memV (x : β → RatFunc K) : V.mulVecLin x ∈ rationalPencilKernel T D a := by
    have shift := map_rationalPencilKernel T D a 0
    rw [add_zero] at shift
    rw [← shift, ← invert x, equiv]
    exact Submodule.mem_map_of_mem (pencil _)
  have reads : ((rationalRead Q).comp V.mulVecLin).comp G.mulVecLin =
      (rationalRead T).comp U.mulVecLin := by
    have h := congrArg Matrix.mulVecLin transfer
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, Matrix.mulVecLin_mul] at h
    exact h
  rw [← reads]
  intro x y eq
  have Qvis := rationalPencil_disjoint_read Q T D a visible
  have e := (LinearMap.disjoint_ker_iff_injOn.mp Qvis) (memV (G.mulVecLin x)) (memV (G.mulVecLin y)) eq
  exact (Matrix.mulVec_injective_iff_isUnit.mpr unit) (fullV e)

end RKResearch.Certified.Graded.Chronological
