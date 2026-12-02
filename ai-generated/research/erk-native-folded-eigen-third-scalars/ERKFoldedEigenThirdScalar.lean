module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! # Exact third-retained-stage scalar eliminants -/
namespace RKResearch.Certified.Graded.Reverse

noncomputable section
variable {K : Type*} [Field K]

/-- The normalized third retained row, after clearing the k=2 and
advance denominators. The parameter m is the retained scalar mass
relative to the chosen nonzero normalization, not a stage index. -/
structure FoldedEigenThirdRows (l ν m k α β : K) : Prop where
  r0 : α+β=m*ν+k
  r1 : 2*(α+l*β)=m*ν^2+k
  r2 : 3*(l-2)*(α+l^2*β)=(l-2)*m*ν^3+k*((l-2)-(l-1)*(ν-1))
  advance : (l-2)*(-α+l*(l-2)*β)=-k*(ν-1)

private theorem third_eliminated_rows {l ν m k α β : K}
    (p : FoldedEigenThirdRows l ν m k α β) :
    (-3*l^2+5*l+2*(l-1)*ν)*k+(l-2)*(3*(l+1)*ν^2-6*l*ν-2*ν^3)*m=0 ∧
    (-l^2+l+2*ν)*k+(l-2)*((l-1)*ν^2-2*l*ν)*m=0 := by
  constructor
  · linear_combination 2*p.r2+6*l*(l-2)*p.r0-3*(l+1)*(l-2)*p.r1
  · linear_combination 2*p.advance+2*l*(l-2)*p.r0-(l-1)*(l-2)*p.r1

variable [CharZero K]

/-- With zero physical retained mass but nonzero discrepancy, the
third clock simply repeats the second live donor's nonunit clock. -/
theorem folded_eigen_third_raw_forces_repeat {l ν k α β : K}
    (l0 : l≠0) (l2 : l≠2) (kn : k≠0)
    (p : FoldedEigenThirdRows l ν 0 k α β) : l=3 ∧ ν=3 := by
  obtain ⟨f,g⟩ := third_eliminated_rows p
  rw [mul_zero,add_zero] at f g
  have f1 := (mul_eq_zero.mp f).resolve_right kn
  have g1 := (mul_eq_zero.mp g).resolve_right kn
  have h : l*(l-2)*(l-3)=0 := by linear_combination f1-(l-1)*g1
  have l3 : l=3 := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero l0 (sub_ne_zero.mpr l2)))
  rw [l3] at g1
  constructor
  · exact l3
  · have d : (2:K)*(ν-3)=0 := by linear_combination g1
    exact sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_left (by norm_num))

/-- If all three retained weights are live and the third does not
repeat the first two reflected clocks, the exact scalar certificate
forces its unit abscissa, zero discrepancy, and zero retained taps.
No division by the possibly vanishing third discrepancy is used. -/
theorem folded_eigen_third_live_forces_unused_unit {l ν k α β : K}
    (l0 : l≠0) (l1 : l≠1) (l2 : l≠2) (n1 : ν≠1) (nl : ν≠l)
    (p : FoldedEigenThirdRows l ν 1 k α β) : ν=0 ∧ k=0 ∧ α=0 ∧ β=0 := by
  obtain ⟨f,g⟩ := third_eliminated_rows p
  rw [mul_one] at f g
  have resultant : 4*ν*(l-2)*(l-ν)^2*(ν-1)=0 := by
    linear_combination (-3*l^2+5*l+2*(l-1)*ν)*g-(-l^2+l+2*ν)*f
  have n0 : ν=0 := by
    by_contra ne
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4:K)≠0) ne)
      (sub_ne_zero.mpr l2)) (pow_ne_zero _ (sub_ne_zero.mpr nl.symm))) (sub_ne_zero.mpr n1)) resultant
  have small : l*(l-1)*k=0 := by
    rw [n0] at g
    linear_combination -g
  have k0 : k=0 := (mul_eq_zero.mp small).resolve_left (mul_ne_zero l0 (sub_ne_zero.mpr l1))
  have a0 := p.r0
  have b0 := p.r1
  rw [n0,k0] at a0 b0
  have elim : (2:K)*(l-1)*β=0 := by linear_combination b0-2*a0
  have β0 : β=0 := (mul_eq_zero.mp elim).resolve_left (mul_ne_zero (by norm_num) (sub_ne_zero.mpr l1))
  have α0 : α=0 := by simpa only [β0,n0,k0,add_zero,mul_zero] using a0
  exact ⟨n0,k0,α0,β0⟩

#print axioms folded_eigen_third_raw_forces_repeat
#print axioms folded_eigen_third_live_forces_unused_unit

end
end RKResearch.Certified.Graded.Reverse
