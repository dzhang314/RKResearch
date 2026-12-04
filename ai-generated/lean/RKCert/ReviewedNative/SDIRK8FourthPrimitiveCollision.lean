module

public import RKCert.ReviewedNative.SDIRK8FourthPrimitivePhysical
public import RKCert.ReviewedNative.PolynomialQuadraticSimpleRootQuotient

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive
open Polynomial PolynomialSimpleQuotient
variable {K : Type*} [Field K] [CharZero K]

theorem both_vanish_at_donor {g v h z w T : K} (r : Reads g v h z w T)
    (ng : g≠0) (hb : B v≠0) (nw : w≠0) (nT : T≠0)
    (donor : (PolynomialSimpleQuotient.three (0:K) v (2*v)).eval h=0) :
    den v h=0 ∧ num v h=0 := by
  rw [PolynomialSimpleQuotient.roots,sub_zero] at donor
  have z₀ : nodal v h=0:=by unfold nodal;rw [donor,zero_mul]
  have p:=path_of_reads r hb
  rw [z₀,mul_zero] at p
  have hden:=(mul_eq_zero.mp p).resolve_right nT
  have d:=r.defect
  rw [hden,mul_zero] at d
  exact ⟨hden,(mul_eq_zero.mp d.symm).resolve_left (mul_ne_zero (pow_ne_zero 2 ng) nw)⟩

theorem third_simple {v h : K} (nv : v≠0)
    (root : (PolynomialSimpleQuotient.three (0:K) v (2*v)).eval h=0) :
    (PolynomialSimpleQuotient.three (0:K) v (2*v)).derivative.eval h≠0 := by
  apply three_simple nv.symm (mul_ne_zero (by norm_num) nv).symm _ root
  intro collision
  apply nv
  linear_combination -collision

variable {p q a b c U V : K[X]}

/-- Native bridge for the deflated necessary equations. A fourth collision
makes *both* U and V zero, hence its numerator has a double root. It is
not necessary to prove the fourth clock distinct from the three donors. -/
theorem deflated_at_physical {g v h z w T : K} (r : Reads g v h z w T)
    (ng : g≠0) (nv : v≠0) (hb : B v≠0) (nw : w≠0) (nT : T≠0)
    (u : U.eval h=num v h) (t : V.eval h=den v h)
    (division : PolynomialSimpleQuotient.three (0:K) v (2*v)*q=
      PolynomialSimpleQuotient.quadratic a b c U V)
    (necessary : (PolynomialSimpleQuotient.quadratic a b c U V).eval h=0) : q.eval h=0 := by
  apply at_all_sites _ _ _ _ _ _ _ h division necessary (third_simple nv)
  intro collision
  obtain ⟨d,n⟩:=both_vanish_at_donor r ng hb nw nT collision
  exact ⟨u.trans n,t.trans d⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive
