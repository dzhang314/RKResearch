module

public import RKCert.ReviewedNative.SDIRK8FourthLocalCubicDivision

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
open Polynomial Primitive DelayedRatio Interpolation MidpointFour
variable {K : Type*} [Field K]

/-- A proper local cubic even at a donor collision. The input z is the
unscaled signed defect; l is the local dimensionless individual defect. -/
theorem proper [CharZero K] {g v h z w T l Q : K} (r : Reads g v h z w T)
    (ng : g≠0) (nv : v≠0) (hb : Primitive.B v≠0) (k : feed v≠0) (nw : w≠0) (nT : T≠0)
    (localRow : l*den v h=num v h)
    (paid : mass g v*gauss (g*(1+h))-l*polynomial (coefP false g v) (g*(1+h))+
      Q*l*(polynomial (coefD false g v) (g*(1+h))-mass g v*l)=0) :
    (k₀ g v).eval h+Q*(k₁ g v).eval h=0 := by
  let e:=C (mass g v)
  let p:=poly g (coefP false g v)
  let t:=poly g (coefD false g v)
  let a:= -(C Q*e)
  let b:=C Q*t-p
  let c:=e*quartic g
  let phi:=PolynomialSimpleQuotient.three (0:K) v (2*v)
  let q:=k₀ g v+C Q*k₁ g v
  have R : raw₀ g v+C Q*raw₁ g v=PolynomialSimpleQuotient.quadratic a b c (n v) (d v) := by
    unfold raw₀ raw₁ PolynomialSimpleQuotient.quadratic
    dsimp only [a,b,c,e,p,t]
    ring
  have divs:=divisions g v nv k
  have div : phi*q=PolynomialSimpleQuotient.quadratic a b c (n v) (d v) := by
    change phi*(k₀ g v+C Q*k₁ g v)=_
    rw [mul_add,show phi*(C Q*k₁ g v)=C Q*(phi*k₁ g v) by ring]
    rw [show phi*k₀ g v=raw₀ g v from divs.1,show phi*k₁ g v=raw₁ g v from divs.2,R]
  have necessary : (PolynomialSimpleQuotient.quadratic a b c (n v) (d v)).eval h=0 := by
    rw [←R,eval_add,eval_mul,eval_C,eval_raw₀,eval_raw₁,←localRow]
    linear_combination (den v h)^2*paid
  have qr : q.eval h=0:=
    deflated_at_physical r ng nv hb nw nT (eval_n v h) (eval_d v h) div necessary
  simpa only [q,eval_add,eval_mul,eval_C] using qr

/-- This is the only conversion from a signed source to a local individual
defect. The original output weight must be nonzero at the site. -/
theorem local_individual {g w d s lam den num : K} (ng : g≠0) (nw : w≠0)
    (signed : w*d=lam*s) (row : s*den=g^2*w*num) :
    ∃z:K,z*den=num ∧ d/g^2=lam*z := by
  refine ⟨s/(g^2*w),?_,?_⟩
  · field_simp [ng,nw]
    linear_combination row
  · field_simp [ng,nw]
    linear_combination signed

theorem local_quartic (f L A z b d p lam : K)
    (stage : L=(lam*z)*(A+b*(lam*z))) (fit : p=lam*f*A+lam^2*b*d) :
    f*L-z*p+(lam^2*b)*z*(d-f*z)=0 := by rw [stage,fit];ring

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
