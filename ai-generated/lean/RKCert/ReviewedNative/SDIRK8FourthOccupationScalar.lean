module

public import RKCert.ReviewedNative.SDIRK8FourthPrimitivePhysical
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive
open DelayedRatio Opening

section Ring
variable {R : Type*} [CommRing R]

/-- The nontrivial pole factor at each of the three original opening
clocks. The remaining factors are the already paid opening guards. -/
def openingPole (v : R) : Fin 3 → R :=
  ![4*v^2+v-2,v^5-9*v^4+14*v^3+16*v^2-6*v-4,2*v^3-8*v^2+v+2]

theorem early_shift_nodal (v : R) (j : Fin 3) :
    nodal v ((j.val:R)*v)=0 := by
  fin_cases j
  · norm_num [nodal]
  · norm_num [nodal]
  · norm_num [nodal]

end Ring

section Field
variable {K : Type*} [Field K] [CharZero K]

/-- No division by an output weight or by the fourth denominator: a
live actual third strict action forces a pole whenever its fourth
clock is one of the three occupied opening clocks. -/
theorem den_eq_zero_of_early_shift {g v h z w T : K}
    (r : Reads g v h z w T) (betaLive : B v≠0) (tap : T≠0) {j : Fin 3}
    (occupied : h=(j.val:K)*v) : den v ((j.val:K)*v)=0 := by
  have eq := path_of_reads r betaLive
  rw [occupied,early_shift_nodal,mul_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_right tap

omit [CharZero K] in
/-- Remove only the three opening guards from an actual pole. -/
theorem openingPole_zero {v : K} (j : Fin 3)
    (one : v-1≠0) (two : v-2≠0) (betaLive : B v≠0) (feedLive : feed v≠0)
    (pole : den v ((j.val:K)*v)=0) : openingPole v j=0 := by
  fin_cases j
  · have e : den v 0=0 := by simpa using pole
    rw [(at_clocks v).1] at e
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero two betaLive)
  · have e : den v v=0 := by simpa using pole
    rw [(at_clocks v).2.1] at e
    exact (mul_eq_zero.mp e).resolve_left one
  · have e : den v (2*v)=0 := by simpa using pole
    rw [(at_clocks v).2.2.1] at e
    exact (mul_eq_zero.mp e).resolve_left (neg_ne_zero.mpr feedLive)

omit [CharZero K] in
/-- Recover the normalized ordinary defect in a reflected row only
when its individual output weight is live. In particular this does
not divide by the actual fourth denominator, which can be zero. -/
theorem normalized_rear_incidence
    {g v h d z w T lam : K} (ng : g≠0) (live : w≠0)
    (raw : Reads g v h z w T) (scale : w*d=lam*z) :
    den v h*(d/g^2)=lam*num v h := by
  rw [mul_div_assoc']
  apply (div_eq_iff (pow_ne_zero 2 ng)).mpr
  apply mul_left_cancel₀ live
  linear_combination lam*raw.defect+den v h*scale

end Field
end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive
