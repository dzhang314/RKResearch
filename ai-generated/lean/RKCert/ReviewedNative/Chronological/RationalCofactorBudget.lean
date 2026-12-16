module

public import RKCert.ReviewedNative.Chronological.SampledMinor
public import Mathlib.FieldTheory.RatFunc.Degree
import Lean.Elab.Tactic.Omega

public section

/-! # Residual degree after the finite and infinite cofactor charges

Removing the common finite factors does not spend the original
primitive-row budget twice: the remaining polynomial still pays
the mixed leading nullity at infinity. -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial

/-- The normalized cofactor, after removal of the finite factors
inherited from the entire rectangular pencil, has exactly the
remaining degree allowance, also charging the infinity loss. -/
theorem affine_subminor_residual_degree
    {K α β ι : Type*} [Field K] [Fintype α] [Fintype β] [Fintype ι]
    [DecidableEq α] [DecidableEq ι]
    (P : Matrix α β K[X]) (R : Finset α) (D : Finset K) (r : ι → α) (c : ι ↪ β)
    (degree : ∀ i j, (P i j).natDegree ≤ if i ∈ R then 1 else 0)
    (nonzero : (P.submatrix r c).det ≠ 0) :
    let S := Finset.univ.filter (fun i => r i ∈ R)
    let loss := Fintype.card β - Fintype.card ι
    let ν := fun a => finrank K (P.map (evalRingHom a)).mulVecLin.ker - loss
    ∃ q : K[X], q ≠ 0 ∧ (P.submatrix r c).det = (∏ a ∈ D, (X-C a)^(ν a))*q ∧
      q.natDegree + (∑ a ∈ D, ν a) +
        (finrank K (affineLeading P R).mulVecLin.ker - loss) ≤ S.card := by
  intro S loss ν
  let Q := P.submatrix r c
  obtain ⟨q,hq⟩ := subminor_sample_factors_dvd P D r c
  change Q.det = (∏ a ∈ D, (X-C a)^ν a)*q at hq
  have q0 : q ≠ 0 := by
    intro z
    apply nonzero
    rw [hq,z,mul_zero]
  let f := ∏ a ∈ D, (X-C a)^ν a
  have f0 : f ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (X_sub_C_ne_zero a)
  have df : f.natDegree = ∑ a ∈ D, ν a := by
    dsimp only [f]
    rw [natDegree_prod _ _ (fun a _ => pow_ne_zero _ (X_sub_C_ne_zero a))]
    simp only [natDegree_pow,natDegree_X_sub_C,mul_one]
  have ctrl (i j) : (Q i j).natDegree ≤ if i ∈ S then 1 else 0 := by
    simpa only [Q,Matrix.submatrix_apply,S,Finset.mem_filter,Finset.mem_univ,true_and] using degree (r i) (c j)
  have comp : affineLeading Q S = (affineLeading P R).submatrix r c := by
    ext i j
    change (P (r i) (c j)).coeff (if i ∈ S then 1 else 0) =
      (P (r i) (c j)).coeff (if r i ∈ R then 1 else 0)
    simp [S]
  have bound := affine_minor_degree_loss Q S ctrl nonzero
  rw [show Q.det=f*q from hq, natDegree_mul f0 q0, df, comp] at bound
  have infLoss := submatrix_kernel_loss (affineLeading P R) r c
  exact ⟨q,q0,hq,by simpa only [add_comm q.natDegree] using
    (Nat.add_le_add_left infLoss ((∑ a ∈ D, ν a)+q.natDegree)).trans bound⟩

/-- If the coordinates of a polynomial vector admit a Bézout read,
a rational scalar whose products with all those coordinates are
polynomial is itself polynomial. -/
theorem rational_scalar_polynomial_of_bezout
    {K ι : Type*} [Field K] [Fintype ι]
    (v u p : ι → K[X]) (s : RatFunc K)
    (bezout : ∑ i, u i*v i = 1)
    (collinear : ∀ i, algebraMap K[X] (RatFunc K) (p i) =
      s*algebraMap K[X] (RatFunc K) (v i)) :
    ∃ q : K[X], algebraMap K[X] (RatFunc K) q = s := by
  let τ := algebraMap K[X] (RatFunc K)
  have comm : τ (∑ i, u i*v i) = ∑ i, τ (u i)*τ (v i) := by simp only [map_sum,map_mul]
  refine ⟨∑ i, u i*p i,?_⟩
  calc
    τ (∑ i, u i*p i) = ∑ i, s*(τ (u i)*τ (v i)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_mul,collinear,mul_left_comm]
    _ = s := by rw [← Finset.mul_sum,← comm,bezout,map_one,mul_one]

/-- The numerical first-deficient cofactor charge. This lemma does
not establish that a concrete scalar model attains the cofactor
allowance; the argument using a guarded scalar kernel is separate. -/
theorem first_deficient_scalar_cofactor_arithmetic
    {g h t ell d ν : ℕ} (large : 3 ≤ g) (ends : t+h = g) (positive : 0 < t)
    (width : ell+1 = g*g+5*g)
    (charge : d+ν+(t-1)+(t-1)+h+1 ≤ ell+t*g) :
    d+ν+5 ≤ 2*g*g+5*g-1 := by
  have product : t*g+h*g=g*g := by rw [← Nat.add_mul,ends]
  have hlg : h ≤ h*g := by
    calc
      h = h*1 := (Nat.mul_one h).symm
      _ ≤ h*g := Nat.mul_le_mul_left h (by omega)
  rw [Nat.mul_assoc]
  omega

end RKResearch.Certified.Graded.Chronological
