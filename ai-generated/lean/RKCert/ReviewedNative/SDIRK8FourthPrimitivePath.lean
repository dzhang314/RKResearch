module

public import RKCert.ReviewedNative.SDIRK8FourthPrimitiveScalar

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive
open DelayedRatio Opening
variable {K : Type*} [Field K]

/-- Remove precisely the common monomial 4 g⁵v², not a stage slope. -/
theorem primitive_row [CharZero K] (g v h z w : K) (ng : g≠0) (nv : v≠0)
    (eq : z*fourthV g (g*v) v (g*h)=w*fourthU g (g*v) v (g*h)) :
    z*den v h=g^2*w*num v h := by
  rw [scale_V,scale_U] at eq
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (4:K)≠0)
    (pow_ne_zero 5 ng)) (pow_ne_zero 2 nv))
  linear_combination eq

/-- With physical, unscaled z and T=(M³w) the only cancelled factor in
this cubic law is g². The defect-line coefficient remains attached. -/
theorem primitive_trace (g v h z w T : K) (ng : g≠0)
    (eq : 6*rawBeta g (g*v)*T=(4*g^2*(g*h)-rawBeta g (g*v)*(4*g-g*h))*z+
      rawBeta g (g*v)*((4*g-g*h)*(g^2+2*g*(g*h)-(g*h)^2)-4*g^2*(g*h))*w) :
    6*B v*T=g*first v h*z+g^3*second v h*w := by
  apply mul_left_cancel₀ (pow_ne_zero 2 ng)
  simp only [rawBeta,B,first,second] at eq ⊢
  linear_combination eq

theorem nodal_multiple {R : Type*} [CommRing R] (g v h z w T : R)
    (row : z*den v h=g^2*w*num v h)
    (tr : 6*B v*T=g*first v h*z+g^3*second v h*w) :
    6*B v*(den v h*T)=6*B v*(g^3*(3*v-2)*w*nodal v h) := by
  linear_combination den v h*tr+g*first v h*row+g^3*w*scalar_identity v h

/-- A literal four-node causal chain has a nonzero T even if internal weights vanish.
Only a genuine nonzero defect-line coefficient is cancelled in this conclusion. -/
theorem cutoff [CharZero K] {g v h z w T : K} (ng : g≠0) (nv : v≠0) (hb : B v≠0)
    (eq : z*fourthV g (g*v) v (g*h)=w*fourthU g (g*v) v (g*h))
    (tr : 6*B v*T=g*first v h*z+g^3*second v h*w) :
    den v h*T=g^3*(3*v-2)*w*nodal v h :=
  mul_left_cancel₀ (mul_ne_zero (by norm_num : (6:K)≠0) hb)
    (nodal_multiple g v h z w T (primitive_row g v h z w ng nv eq) tr)

theorem extra_impossible {g v h T w : K} (nv : v≠0) (n₁ : v≠1) (n₂ : v≠2) (nT : T≠0)
    (law : den v h*T=g^3*(3*v-2)*w*nodal v h) : h≠2-v := by
  intro hclock
  subst h
  have vanish : nodal v (2-v)=0:=by unfold nodal;ring
  rw [vanish,mul_zero,(at_clocks v).2.2.2] at law
  apply nT
  exact (mul_eq_zero.mp law).resolve_left
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 nv)) (sub_ne_zero.mpr n₂))
      (pow_ne_zero _ (sub_ne_zero.mpr n₁)))

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive
