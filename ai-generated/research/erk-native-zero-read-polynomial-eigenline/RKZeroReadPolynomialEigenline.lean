module

public import RKShiftedEulerPolynomial
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Tactic.LinearCombination
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # A paid zero top read pins the affine primitive eigenline to zero clock -/
namespace RKCert.Forward.ZeroReadEigenline

open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K]

private theorem coeff_euler (G : K[X]) (k : ℕ) :
    (X*G.derivative).coeff k=G.coeff k*(k:K) := by
  cases k with
  | zero => simp only [coeff_X_mul_zero,Nat.cast_zero,mul_zero]
  | succ k => simp only [coeff_X_mul,coeff_derivative,
      Nat.cast_add,Nat.cast_one]

/-- A normalized, zero-top-slot eigenrelation has centre zero. If
the input has a nonzero top coefficient, read the highest slot.
Otherwise the reduction is exact multiplication by X-a and the
least occupied coefficient of the input detects the shift. -/
theorem zero_read_eigen_shift_zero [CharZero K] {n : ℕ} {U G D : K[X]}
    {a eigval : K} (un : U≠0) (eigNZ : eigval≠0) (top : G.coeff n=0)
    (reduction : G=(X-C a)*U-C (U.coeff n)*D)
    (eigen : C (2-eigval)*G+X*G.derivative=C (eigval*a)*U) :
    a=0 := by
  by_cases leading : U.coeff n=0
  · have simple : G=X*U-C a*U := by
      simpa only [leading,map_zero,zero_mul,sub_zero,sub_mul] using reduction
    let d := U.natTrailingDegree
    have Utr : U.coeff d≠0 := coeff_natTrailingDegree_ne_zero.mpr un
    have XU0 : (X*U).coeff d=0 := by
      cases hd : d with
      | zero =>
        exact coeff_X_mul_zero U
      | succ j =>
        rw [coeff_X_mul]
        apply coeff_eq_zero_of_lt_natTrailingDegree
        change j < d
        omega
    have gtrail : G.coeff d= - (a*U.coeff d) := by
      rw [simple,coeff_sub,XU0,coeff_C_mul,zero_sub]
    have read := congrArg (fun P : K[X]=>P.coeff d) eigen
    simp only [coeff_add,coeff_C_mul,coeff_euler,gtrail] at read
    have positiveNat : (2+(d:K))≠0 := by
      have h : ((d+2:ℕ):K)≠0 := Nat.cast_ne_zero.mpr (by omega)
      simpa only [Nat.cast_add,Nat.cast_ofNat,add_comm] using h
    by_contra off
    have product : (2+(d:K))*a*U.coeff d=0 := by
      linear_combination -read
    exact (mul_ne_zero (mul_ne_zero positiveNat off) Utr) product
  · have read := congrArg (fun P : K[X]=>P.coeff n) eigen
    simp only [coeff_add,coeff_C_mul,coeff_euler,top,mul_zero,zero_mul,add_zero] at read
    exact (mul_eq_zero.mp ((mul_eq_zero.mp read.symm).resolve_right leading)).resolve_left eigNZ

/-- With a nonzero reduced fit, the same assertion gives the actual
monomial profile, not merely scalar equality at sampled nodes. -/
theorem zero_read_eigen_monomial [CharZero K] {n : ℕ} {U G D : K[X]}
    {a eigval : K} (un : U≠0) (gn : G≠0) (eigNZ : eigval≠0)
    (top : G.coeff n=0) (reduction : G=(X-C a)*U-C (U.coeff n)*D)
    (eigen : C (2-eigval)*G+X*G.derivative=C (eigval*a)*U) :
    a=0 ∧ ∃ e : ℕ, ∃ g : K,g≠0 ∧ G=monomial e g := by
  have a0 := zero_read_eigen_shift_zero un eigNZ top reduction eigen
  have paid : C (2-eigval)*G+X*G.derivative=0 := by
    simpa only [a0,mul_zero,map_zero,zero_mul] using eigen
  have eu : X*G.derivative=C (eigval-2)*G := by
    simp only [map_sub,map_ofNat] at paid ⊢
    linear_combination paid
  exact ⟨a0,RKCert.Forward.ShiftedEuler.euler_monomial gn eu⟩

#print axioms zero_read_eigen_shift_zero
#print axioms zero_read_eigen_monomial

end RKCert.Forward.ZeroReadEigenline
end
