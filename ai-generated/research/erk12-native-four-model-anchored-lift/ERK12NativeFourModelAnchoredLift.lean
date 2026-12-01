module
public import ERKNativeFiniteClockFactors
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

/-- A degree-six polynomial with a double origin anchor that
vanishes at four distinct nonzero clocks is exactly a scalar
multiple of the corresponding doubly anchored quartic product. -/
theorem four_model_double_anchor_line
    (S : Finset K) (four : S.card=4) (nonzero : ∀ x ∈ S,x ≠ 0)
    (F : K[X]) (fd : F.natDegree ≤ 6) (f0 : F.eval 0=0)
    (d0 : F.derivative.eval 0=0) (values : ∀ x ∈ S,F.eval x=0) :
    ∃ k : K,F=C k*((X:K[X])^2*finiteClockFactors S) := by
  have a0 : F.coeff 0=0 := by rwa [coeff_zero_eq_eval_zero]
  have a1 : F.coeff 1=0 := by
    have e : F.derivative.coeff 0=0 := by rwa [coeff_zero_eq_eval_zero]
    rw [coeff_derivative] at e
    simpa using e
  have div : (X:K[X])^2∣F := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    have either : n=0 ∨ n=1 := by omega
    rcases either with rfl|rfl
    · exact a0
    · exact a1
  obtain ⟨U,rep⟩ := div
  have ud : U.natDegree ≤ 4 := by
    by_cases uz : U=0
    · simp [uz]
    · rw [rep,natDegree_X_pow_mul 2 uz] at fd
      omega
  have uv (x : K) (hx : x ∈ S) : U.eval x=0 := by
    have e := values x hx
    rw [rep,eval_mul,eval_pow,eval_X] at e
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 (nonzero x hx))
  obtain ⟨Q,qd,qrep⟩ := finite_clock_factors_divide_paid_polynomial S U (s:=0)
    (by simpa only [four,add_zero] using ud) uv
  let k := Q.coeff 0
  have const : Q=C k := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero qd)
  refine ⟨k,?_⟩
  rw [rep,qrep,const]
  ring

/-- Since both monic leaders are the same, the only possible
difference below the fifth degree vanishes on all five nodes. -/
theorem monic_quintic_eq_full_clock_factors
    (M : Finset K) (five : M.card=5) (D : K[X]) (mon : D.Monic)
    (Dd : D.natDegree=5) (values : ∀ x ∈ M,D.eval x=0) :
    D=finiteClockFactors M := by
  let P := finiteClockFactors M
  have pm : P.Monic := finite_clock_factors_monic M
  have pd : P.natDegree=5 := (finite_clock_factors_degree M).trans five
  have d5 : D.coeff 5=1 := by rw [←Dd,coeff_natDegree,mon.leadingCoeff]
  have p5 : P.coeff 5=1 := by rw [←pd,coeff_natDegree,pm.leadingCoeff]
  have degree : (D-P).natDegree ≤ 4 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_cases e : n=5
    · rw [e,coeff_sub,d5,p5,sub_self]
    · have h : 5<n := by omega
      rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (by rwa [Dd]),
        coeff_eq_zero_of_natDegree_lt (by rwa [pd]),sub_self]
  change D=P
  apply sub_eq_zero.mp
  have room : 4<M.card := by rw [five]; decide
  apply equal_poly_of_natDegree_lt_finite_grid M (degree.trans_lt room) (by rw [natDegree_zero,five]; decide)
  intro x hx
  have old : P.eval x=0 := finite_clock_factors_eval_zero M hx
  rw [eval_sub,values x hx,old,sub_self,eval_zero]

#print axioms four_model_double_anchor_line
#print axioms monic_quintic_eq_full_clock_factors
end
end RKResearch.Certified.Graded.ERK12
end
