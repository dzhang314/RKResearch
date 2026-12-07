module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentSmallTerms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Three cancelled rational rear ratios and their exact live guards.
All blowup integrality arguments use these same scalar identities. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

variable {K : Type*} [Field K] [CharZero K]

theorem rear_ratios_cancelled (v : K)
    (nv : v≠0) (n1 : v-1≠0) (nc : 2*v-1≠0) (n2 : v-2≠0) :
    headP0 v≠0 ∧ headP1 v≠0 ∧
    headP1 v/headP0 v=-(2*v-1)*(v-2)/(v*(v-1)) ∧
    2*headP2 v/headP0 v=(v-1)*(v-2)/v^2 ∧
    4*headP2 v/headP1 v=-2*(v-1)^2/(v*(2*v-1)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold headP0
    exact mul_ne_zero (mul_ne_zero (by norm_num : (2:K)≠0) (pow_ne_zero _ nv)) n1
  · unfold headP1
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-2:K)≠0) nv) nc) n2
  · unfold headP1 headP0
    field_simp [nv,n1] <;> ring
  · unfold headP2 headP0
    field_simp [nv,n1] <;> ring
  · unfold headP2 headP1
    field_simp [nv,nc,n2] <;> ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
