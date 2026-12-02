module

public import RKCert.ReviewedNative.NativePrimitiveMoments

@[expose] public section

/-! # Consecutive formal primitive marks at any nonzero endpoint -/
namespace RKResearch.Certified.Graded.NativeMoments
open Polynomial
open scoped Classical

variable {K : Type*} [Field K] [CharZero K]

private theorem primitive_endpoint_coefficient_moment {n : ℕ}
    (a : Fin n→K) (m : ℕ) (z : K) :
    (primitive (X^m*ofFn n a)).eval z=
      z^(m+1)*∑ j : Fin n,(a j*z^j.val)/((m+j.val+1:ℕ):K) := by
  rw [ofFn_eq_sum_monomial,Finset.mul_sum,map_sum,eval_finsetSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [X_pow_mul_monomial,primitive_monomial,eval_monomial]
  have hz : z^(m+j.val+1)=z^(m+1)*z^j.val := by
    rw [show m+j.val+1=(m+1)+j.val by omega,pow_add]
  rw [Nat.add_comm j.val m,hz]
  ring

/-- At any nonzero endpoint, a consecutive run of d+1 weighted
formal primitive moments detects each polynomial of degree at
most d. The first power can be arbitrary. The result needs only a
characteristic-zero field, not positivity or analytic integration. -/
theorem primitive_shifted_marks_detect_at {P : K[X]} {d : ℕ}
    (degree : P.natDegree≤d) {z : K} (nz : z≠0) (m : ℕ)
    (test : ∀ i : Fin (d+1), (primitive (X^(m+i.val)*P)).eval z=0) : P=0 := by
  let a : Fin (d+1)→K := toFn (d+1) P
  have rep : ofFn (d+1) a=P := ofFn_comp_toFn_eq_id_of_natDegree_lt (by omega)
  let a' : Fin (d+1)→K := fun j=>a j*z^j.val
  let x : Fin (d+1)→K := fun i=>(i.val:K)
  let y : Fin (d+1)→K := fun j=>((m+j.val+1:ℕ):K)
  have xi : Function.Injective x := fun _ _ e=>Fin.ext (Nat.cast_injective e)
  have yi : Function.Injective y := by
    intro j k e
    have h : m+j.val+1=m+k.val+1 := Nat.cast_injective e
    exact Fin.ext (by omega)
  have den (i j : Fin (d+1)) : x i+y j≠0 := by
    dsimp [x,y]
    rw [←Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (by omega)
  have fit (i : Fin (d+1)) : (∑ j,a' j/(x i+y j))=0 := by
    have h := test i
    rw [←rep,primitive_endpoint_coefficient_moment] at h
    have q := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ nz)
    convert q using 1
    apply Finset.sum_congr rfl
    intro j _
    dsimp [a',x,y]
    rw [←Nat.cast_add]
    congr 2
    omega
  have zA := cauchy_kernel x y a' xi yi den fit
  have a0 (j : Fin (d+1)) : a j=0 :=
    (mul_eq_zero.mp (zA j)).resolve_right (pow_ne_zero _ nz)
  rw [←rep,show a=0 from funext a0,map_zero]

#print axioms primitive_shifted_marks_detect_at

end RKResearch.Certified.Graded.NativeMoments
