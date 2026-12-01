module
public import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded
open Polynomial
variable {K : Type*} [Field K] [CharZero K]

private theorem coeff_shifted_euler_product (P : K[X]) (n : ℕ) :
    (X*P.derivative).coeff n=(n:K)*P.coeff n := by
  cases n with
  | zero => simp
  | succ k => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

/-- A nonzero polynomial satisfying the shifted Euler equation
is exactly one monomial about the shift. Characteristic zero
is essential for distinct powers to have distinct eigenvalues. -/
theorem shifted_euler_forces_single_power (a t : K) (F : K[X]) (F0 : F ≠ 0)
    (law : (X-C a)*F.derivative=C t*F) :
    F=C F.leadingCoeff*(X-C a)^F.natDegree ∧ t=(F.natDegree:K) := by
  let P := taylor a F
  let n := F.natDegree
  have shift := congrArg (fun G : K[X]=>taylor a G) law
  simp only [taylor_mul,taylor_X_sub_C,taylor_derivative,taylor_C] at shift
  change X*P.derivative=C t*P at shift
  have coef (i : ℕ) : ((i:K)-t)*P.coeff i=0 := by
    have h := congrArg (fun G : K[X]=>G.coeff i) shift
    change (X*P.derivative).coeff i=(C t*P).coeff i at h
    rw [coeff_shifted_euler_product,coeff_C_mul] at h
    linear_combination h
  have top : P.coeff n=F.leadingCoeff := coeff_taylor_natDegree a F
  have topNe : P.coeff n ≠ 0 := by rw [top]; exact leadingCoeff_ne_zero.mpr F0
  have exactT : t=(n:K) :=
    (sub_eq_zero.mp ((mul_eq_zero.mp (coef n)).resolve_right topNe)).symm
  refine ⟨?_,exactT⟩
  apply taylor_injective a
  rw [taylor_mul,taylor_C,taylor_pow,taylor_X_sub_C,C_mul_X_pow_eq_monomial]
  change P=monomial n F.leadingCoeff
  ext i
  by_cases atN : i=n
  · subst i
    rw [top,coeff_monomial_same]
  · have different : (i:K) ≠ (n:K) := fun e=>atN (Nat.cast_injective e)
    have h := coef i
    rw [exactT] at h
    rw [(mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr different),
      coeff_monomial_of_ne _ atN]

/-- In particular all roots of a nonzero shifted Euler
polynomial must be at that single shift. -/
theorem root_of_shifted_euler_eq_shift {a t x : K} {F : K[X]} (F0 : F ≠ 0)
    (law : (X-C a)*F.derivative=C t*F) (root : F.eval x=0) : x=a := by
  by_contra off
  obtain ⟨rep,_⟩ := shifted_euler_forces_single_power a t F F0 law
  have impossible := mul_ne_zero (leadingCoeff_ne_zero.mpr F0)
    (pow_ne_zero F.natDegree (sub_ne_zero.mpr off))
  have e := root
  nth_rw 1 [rep] at e
  rw [eval_mul,eval_C,eval_pow,eval_sub,eval_X,eval_C] at e
  exact impossible e

#print axioms shifted_euler_forces_single_power
#print axioms root_of_shifted_euler_eq_shift
end RKResearch.Certified.Graded
end
