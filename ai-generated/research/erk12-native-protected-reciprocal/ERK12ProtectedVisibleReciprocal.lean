module
public import RKCert.ReviewedNative.ERK11BudgetFiveVisibleTap
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.ProtectedPools

variable {K : Type*} [Field K]

/-- L=5 scalar consequence of the h-invisible commutators. The
distinct-clock candidate at the protected penultimate position is
paid only through a true nonzero h-read. This proof does not need
an assumption that either first adjacent clock gap is nonzero. -/
theorem protected_five_reciprocal_two_zero
    (y₀ y₁ y₂ a r₂ r₃ H U V : K)
    (Hne : H≠0) (Une : U≠0)
    (adj₀ : y₀=y₁ → y₀*a=5) (adj₁ : y₁=y₂ → y₁*a=4)
    (d₁ : (y₀-y₁)*(r₃*H)=0) (d₂ : (y₁-y₂)*(r₂*H)=0)
    (dY₁ : (y₀-y₁)*(r₂*U+r₃*V)=0) :
    r₂=0 := by
  by_cases eq : y₁=y₂
  · have gap : y₀-y₁≠0 := by
      intro zero
      have yy := sub_eq_zero.mp zero
      have a₀ := adj₀ yy
      have a₁ := adj₁ eq
      rw [yy,a₁] at a₀
      have impossible : (1:K)=0 := by linear_combination -a₀
      exact one_ne_zero impossible
    have e₃ := (mul_eq_zero.mp ((mul_eq_zero.mp d₁).resolve_left gap)).resolve_right Hne
    have left := (mul_eq_zero.mp dY₁).resolve_left gap
    rw [e₃,zero_mul,add_zero] at left
    exact (mul_eq_zero.mp left).resolve_right Une
  · exact (mul_eq_zero.mp ((mul_eq_zero.mp d₂).resolve_left (sub_ne_zero.mpr eq))).resolve_right Hne

/-- The single needed h-read after a leading commutator makes the
budget-four geometric relation automatic in the unequal-clock
branch. The equal-clock alternative is paid instead by the
ordinary adjacent-word read. -/
theorem protected_four_reciprocal_two_zero
    {y₀ y₁ r₂ H : K} (Hne : H≠0) (gap : y₀≠y₁)
    (d : (y₀-y₁)*(r₂*H)=0) : r₂=0 :=
  (mul_eq_zero.mp ((mul_eq_zero.mp d).resolve_left (sub_ne_zero.mpr gap))).resolve_right Hne

variable [CharZero K]

/-- At a genuinely single nonendpoint clock, the true order
responses 3,4,5 cannot obey the top-visible geometric relation.
This detects any nonzero ordinary read, including signed contrasts. -/
theorem localized_top_visible_five_not_geometric
    {y w mu₃ mu₄ mu₅ : K} (yne : y≠0) (wne : w≠0)
    (third : mu₃=w*y^3/(6:K)) (fourth : mu₄=w*y^4/(24:K))
    (fifth : mu₅=w*y^5/(120:K)) :
    mu₄^2≠mu₃*mu₅ := by
  have n : mu₄≠0 := by
    rw [fourth]
    exact div_ne_zero (mul_ne_zero wne (pow_ne_zero _ yne)) (by norm_num)
  have identity : (4:K)*mu₄^2=5*(mu₃*mu₅) := by
    rw [third,fourth,fifth]
    ring
  intro geom
  have zz : mu₄^2=0 := by linear_combination 5*geom-identity
  exact (pow_ne_zero 2 n) zz

#print axioms protected_five_reciprocal_two_zero
#print axioms protected_four_reciprocal_two_zero
#print axioms localized_top_visible_five_not_geometric

end RKResearch.Certified.Graded.ERK12.ProtectedPools
end
