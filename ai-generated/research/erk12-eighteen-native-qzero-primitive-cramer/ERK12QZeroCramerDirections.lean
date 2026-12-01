module
public import ERK12QZeroRoundedRealSound
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.QZeroSquare

open scoped BigOperators
noncomputable section

def rowDot5 (m p : Nat → ℝ) : ℝ :=
  m 0*p 0+m 1*p 1+m 2*p 2+m 3*p 3+m 4*p 4

theorem rowDot5_as_sum (m p : Nat → ℝ) :
    rowDot5 m p=∑ j∈Finset.range 5,m j*p j := by
  norm_num [rowDot5,Finset.sum_range_succ]

/-- Cramer's rule without division for the true two-constant-row
kernel. The three remaining original coordinates are the parameters. -/
theorem scaled_basis_span_early (m : Nat → Nat → ℝ) (p : Nat → ℝ)
    (e0 : rowDot5 (m 0) p=0) (e1 : rowDot5 (m 1) p=0) (j : Nat) (bound : j < 5) :
    let d := pivotDet realOps true m
    let K := scaledBasis realOps true m d
    d*p j=p 2*K 0 j+p 3*K 1 j+p 4*K 2 j := by
  simp only [rowDot5] at e0 e1
  dsimp only
  interval_cases j <;> norm_num [scaledBasis,pivotSize,pivotDet,det2,sub,realOps]
  · linear_combination m 1 1*e0 - m 0 1*e1
  · linear_combination m 0 0*e1 - m 1 0*e0
  · ring
  · ring
  · ring

/-- The complementary actual gate has three constant rows and
two remaining physical polynomial coefficients. The interval
program's Cramer vectors are exactly the denominator-free basis. -/
theorem scaled_basis_span_no_early (m : Nat → Nat → ℝ) (p : Nat → ℝ)
    (e0 : rowDot5 (m 0) p=0) (e1 : rowDot5 (m 1) p=0) (e2 : rowDot5 (m 2) p=0)
    (j : Nat) (bound : j < 5) :
    let d := pivotDet realOps false m
    let K := scaledBasis realOps false m d
    d*p j=p 3*K 0 j+p 4*K 1 j := by
  simp only [rowDot5] at e0 e1 e2
  dsimp only
  interval_cases j <;> norm_num [scaledBasis,pivotSize,pivotDet,det3,det2,skip,sub,realOps]
  · linear_combination (m 1 1*m 2 2-m 1 2*m 2 1)*e0 -
      (m 0 1*m 2 2-m 0 2*m 2 1)*e1+(m 0 1*m 1 2-m 0 2*m 1 1)*e2
  · linear_combination -(m 1 0*m 2 2-m 1 2*m 2 0)*e0 +
      (m 0 0*m 2 2-m 0 2*m 2 0)*e1-(m 0 0*m 1 2-m 0 2*m 1 0)*e2
  · linear_combination (m 1 0*m 2 1-m 1 1*m 2 0)*e0 -
      (m 0 0*m 2 1-m 0 1*m 2 0)*e1+(m 0 0*m 1 1-m 0 1*m 1 0)*e2
  · ring
  · ring

#print axioms scaled_basis_span_early
#print axioms scaled_basis_span_no_early

end
end RKResearch.Certified.Graded.ERK12.QZeroSquare
end
