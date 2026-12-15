module

public import RKCert.ReviewedNative.Chronological.RationalReadKernelDimensions
public import Mathlib.FieldTheory.RatFunc.Degree
import Lean.Elab.Tactic.Omega

open scoped BigOperators

public section

/-! # Degree bounds for constant reads of affine rational pencils

An observing read that jointly detects every direction with the
leading pencil coefficient cannot hide positive growth. This is a
degree argument: no completion or specialization at infinity is
needed. -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Polynomial

variable {K : Type*} [Field K]

/-- Affine translation of the parameter preserves rational degree. -/
@[simp] theorem parameterShift_intDegree (a : K) (f : RatFunc K) :
    (parameterShift a f).intDegree = f.intDegree := by
  by_cases nz : f = 0
  · simp [nz]
  let N := algebraMap (Polynomial K) (RatFunc K) f.num
  let D := algebraMap (Polynomial K) (RatFunc K) f.denom
  have n0 : N ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.num_ne_zero nz)
  have d0 : D ≠ 0 := RatFunc.algebraMap_ne_zero f.denom_ne_zero
  have sn : parameterShift a N ≠ 0 := by
    simpa only [map_zero] using (parameterShift a).injective.ne n0
  have sd : parameterShift a D ≠ 0 := by
    simpa only [map_zero] using (parameterShift a).injective.ne d0
  calc
    (parameterShift a f).intDegree = (parameterShift a N / parameterShift a D).intDegree := by
      rw [← map_div₀, show N / D = f from RatFunc.num_div_denom f]
    _ = _ := by
      rw [RatFunc.intDegree_div sn sd]
      simp [N, D, parameterShift_polynomial, Polynomial.natDegree_comp, RatFunc.intDegree]

private theorem sum_intDegree_le {β : Type*} (s : Finset β) (f : β → RatFunc K)
    {d : ℤ} (nonneg : 0 ≤ d) (h : ∀ i ∈ s, (f i).intDegree ≤ d) :
    (∑ i ∈ s, f i).intDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nonneg
  | insert i s notMem ih =>
    rw [Finset.sum_insert notMem]
    have boundi := h i (Finset.mem_insert_self i s)
    by_cases zs : (∑ j ∈ s, f j) = 0
    · simpa [zs] using boundi
    by_cases zsum : f i + ∑ j ∈ s, f j = 0
    · simpa [zsum] using nonneg
    have bsum : (f i + ∑ j ∈ s, f j).intDegree ≤
        max (f i).intDegree (∑ j ∈ s, f j).intDegree := by
      solve_by_elim only [RatFunc.intDegree_add_le, zs, zsum]
    exact bsum.trans (max_le boundi (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

variable {ι κ η : Type*} [Fintype ι]

/-- A constant matrix read does not increase any nonnegative
coordinatewise bound on rational growth. -/
theorem rationalRead_intDegree_le (A : Matrix κ ι K) (v : ι → RatFunc K)
    {d : ℤ} (nonneg : 0 ≤ d) (bv : ∀ i, (v i).intDegree ≤ d) :
    ∀ j, (rationalRead A v j).intDegree ≤ d := by
  intro j
  change (∑ i, RatFunc.C (A j i) * v i).intDegree ≤ d
  refine sum_intDegree_le Finset.univ _ nonneg ?_
  intro i _
  by_cases hz : RatFunc.C (A j i) = 0
  · simpa [hz] using nonneg
  by_cases zv : v i = 0
  · simpa [zv] using nonneg
  rw [RatFunc.intDegree_mul hz zv, RatFunc.intDegree_C, zero_add]
  exact bv i

/-- If the leading read D and the observation Q detect all constant
directions jointly, a rational pencil state grows no faster than
its observation, for any nonnegative degree bound. -/
theorem rationalPencil_intDegree_le_of_read [Fintype κ] [Fintype η]
    (T D : Matrix κ ι K) (Q : Matrix η ι K)
    (detect : Disjoint D.mulVecLin.ker Q.mulVecLin.ker)
    (a : K) (v : ι → RatFunc K) (hv : v ∈ rationalPencilKernel T D a)
    {d : ℤ} (nonneg : 0 ≤ d)
    (obs : ∀ j, (rationalRead Q v j).intDegree ≤ d) :
    ∀ i, (v i).intDegree ≤ d := by
  classical
  by_contra! fail
  obtain ⟨i, hi⟩ := fail
  obtain ⟨imax, _, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun i => (v i).intDegree) ⟨i, Finset.mem_univ i⟩
  let b := (v imax).intDegree
  have above : d < b := hi.trans_le (hmax i (Finset.mem_univ _))
  have b0 : 0 ≤ b := nonneg.trans above.le
  have b1 : 0 ≤ b - 1 := by omega
  have degreeT := rationalRead_intDegree_le T v b0 (fun i => hmax i (Finset.mem_univ _))
  let z : RatFunc K := RatFunc.X + algebraMap K (RatFunc K) a
  have zdegree : z.intDegree = 1 := by
    have eq : parameterShift a (RatFunc.X : RatFunc K) = z := parameterShift_X a
    rw [← eq, parameterShift_intDegree, RatFunc.intDegree_X]
  have znz : z ≠ 0 := by
    intro h
    simp [h] at zdegree
  have degreeD : ∀ j, (rationalRead D v j).intDegree ≤ b-1 := by
    intro j
    by_cases dj : rationalRead D v j = 0
    · simpa [dj] using b1
    have eq : rationalRead T v j = z * rationalRead D v j :=
      congrFun ((mem_rationalPencilKernel T D a v).mp hv) j
    have h := degreeT j
    rw [eq, RatFunc.intDegree_mul znz dj, zdegree] at h
    omega
  let A := pencilRowStack D Q
  have kerA : A.mulVecLin.ker = ⊥ :=
    (pencilRowStack_ker D Q).trans (disjoint_iff.mp detect)
  obtain ⟨L, hL⟩ := A.mulVecLin.exists_leftInverse_of_injective kerA
  let B := L.toMatrix'
  have readB : B.mulVecLin = L := LinearMap.ext fun w => LinearMap.toMatrix'_mulVec L w
  have inv : B * A = 1 := by
    apply Matrix.toLin'.injective
    change (B*A).mulVecLin = (1 : Matrix ι ι K).mulVecLin
    rw [Matrix.mulVecLin_mul, readB, hL, Matrix.mulVecLin_one]
  have eq : rationalRead B (rationalRead A v) = v := by
    change ((rationalRead B).comp (rationalRead A)) v = v
    rw [← rationalRead_mul, inv]
    simp [rationalRead, Matrix.map_one, Matrix.mulVecLin_one]
  have smaller : d ≤ b-1 := by omega
  have degA : ∀ i, (rationalRead A v i).intDegree ≤ b-1 := by
    intro i
    rcases i with i | i
    · simpa only [A, rationalRead, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.map_apply, pencilRowStack_inl] using degreeD i
    · simpa only [A, rationalRead, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.map_apply, pencilRowStack_inr] using (obs i).trans smaller
  have final := rationalRead_intDegree_le B (rationalRead A v) b1 degA imax
  rw [eq] at final
  change b ≤ b-1 at final
  omega

end RKResearch.Certified.Graded.Chronological
