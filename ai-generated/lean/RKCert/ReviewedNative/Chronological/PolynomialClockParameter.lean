module

public import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # Two polynomial clock coefficients determine the monic parameter -/

namespace RKResearch.Certified.Graded.Chronological

open Polynomial

variable {K : Type*} [Field K]

private theorem coeff_taylor_one_below_lead (p : K[X]) (pos : 0<p.natDegree) :
    (taylor 1 p).coeff (p.natDegree-1)=p.coeff (p.natDegree-1)+(p.natDegree:K)*p.leadingCoeff := by
  let f := p.eraseLead
  let n := p.natDegree
  let j := n-1
  have hn : j+1=n := Nat.sub_add_cancel pos
  have jn : j<n := by omega
  have bound : f.natDegree≤j := eraseLead_natDegree_le p
  have rem : (taylor 1 f).coeff j=p.coeff j := by
    have orig : f.coeff j=p.coeff j := eraseLead_coeff_of_ne _ jn.ne
    by_cases eq : f.natDegree=j
    · rw [← eq,coeff_taylor_natDegree,← coeff_natDegree,eq,orig]
    · have lt := lt_of_le_of_ne bound eq
      rw [coeff_eq_zero_of_natDegree_lt (show (taylor 1 f).natDegree<j by simpa using lt),
        ← orig,coeff_eq_zero_of_natDegree_lt lt]
  have expansion : taylor 1 p=taylor 1 f+C p.leadingCoeff*(X+1)^n := by
    have mono : taylor (1:K) (C p.leadingCoeff*X^n)=C p.leadingCoeff*(X+1)^n := by
      rw [C_mul_X_pow_eq_monomial,taylor_monomial,map_one]
    rw [← mono,← map_add]
    exact congrArg (taylor (1:K)) (eraseLead_add_C_mul_X_pow p).symm
  have choose : n.choose j=n := by
    simpa only [hn] using Nat.choose_succ_self_right j
  change (taylor 1 p).coeff j=p.coeff j+(n:K)*p.leadingCoeff
  rw [expansion,coeff_add,rem,coeff_C_mul,coeff_X_add_one_pow,choose,mul_comm p.leadingCoeff (n:K)]

/-- For a genuine positive-degree polynomial, if the cleared
clock error loses the top two powers then its clock is the scalar
numerator coefficient and its monic denominator shift is exactly
the polynomial degree in the base field. No characteristic-zero
or division by the degree is used. -/
theorem polynomial_clock_shift_of_two_lost_coeffs
    (p : K[X]) (pos : 0<p.natDegree) (y μ ε : K) (μ₀ : μ≠0) :
    let e := C y*(X*p)+C (y*ε)*p-C μ*(X*taylor 1 p)
    e.natDegree<p.natDegree → y=μ ∧ ε=(p.natDegree:K) := by
  intro e small
  let n := p.natDegree
  have lc : p.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr (by
    intro z
    simp [z] at pos)
  have top := coeff_eq_zero_of_natDegree_lt (small.trans (Nat.lt_succ_self n))
  change e.coeff (n+1)=0 at top
  have far : p.coeff (n+1)=0 := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self n)
  simp only [e,coeff_sub,coeff_add,coeff_C_mul,coeff_X_mul,far,mul_zero,add_zero,
    show p.coeff n=p.leadingCoeff from coeff_natDegree,show (taylor 1 p).coeff n=p.leadingCoeff from coeff_taylor_natDegree 1 p] at top
  have same : y=μ := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_right lc
    rw [sub_mul]
    exact top
  have step (q : K[X]) : (X*q).coeff n=q.coeff (n-1) := by
    exact (congrArg (fun k => (X*q).coeff k) (Nat.sub_add_cancel pos).symm).trans (coeff_X_mul q _)
  have second := coeff_eq_zero_of_natDegree_lt small
  change e.coeff n=0 at second
  simp only [e,coeff_sub,coeff_add,coeff_C_mul,step,show p.coeff n=p.leadingCoeff from coeff_natDegree] at second
  have lower : (taylor (1:K) p).coeff (n-1)=p.coeff (n-1)+(n:K)*p.leadingCoeff :=
    coeff_taylor_one_below_lead p pos
  rw [lower] at second
  have e0 : (ε-(n:K))*(μ*p.leadingCoeff)=0 := by
    rw [same] at second
    calc
      _ = μ*p.coeff (n-1)+μ*ε*p.leadingCoeff-
          μ*(p.coeff (n-1)+(n:K)*p.leadingCoeff) := by ring
      _ = 0 := second
  exact ⟨same,sub_eq_zero.mp ((mul_eq_zero.mp e0).resolve_right (mul_ne_zero μ₀ lc))⟩

end RKResearch.Certified.Graded.Chronological
