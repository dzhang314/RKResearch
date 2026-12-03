module

public import RKCert.ReviewedNative.SDIRK8DelayedRatioScalar
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Restore physical units in the four local equations. The only
normalization is by the common nonzero diagonal, never by an individual
weight, head coefficient, or shift-dependent factor. -/
namespace RKResearch.Certified.Graded.DelayedRatio
variable {K : Type*} [Field K] [CharZero K]

def rawBeta (g t : K) := g^2+2*g*t-t^2
def rawSlope (g t : K) := g^2*(3*t-2*g)
def rawFeed (g t : K) := 4*t*g^2-rawBeta g t*(2*g-t)

theorem raw_four_equations {g t a y z e : K} (ng : g≠0) (nt : t≠0) (ne : e≠0)
    (two : rawFeed g t*e=2*rawSlope g t*t^2*a)
    (three : rawFeed g t*y=6*rawSlope g t*t^2*z)
    (cubic : t*y=4*t^2*a-e)
    (defect : 24*g^2*t^2*(2*t-g)*z=(3*t*(4*g^2+rawBeta g t)-4*g*rawBeta g t)*y-3*rawBeta g t*e) :
    t=g ∨ t=2*g := by
  let u:=t/g
  let x:=a/g
  let v:=y/g^2
  let q:=e/g^3
  have ut : t=u*g := (div_eq_iff ng).mp (rfl : t/g=u)
  have ax : a=x*g := (div_eq_iff ng).mp (rfl : a/g=x)
  have yv : y=v*g^2 := (div_eq_iff (pow_ne_zero 2 ng)).mp (rfl : y/g^2=v)
  have eq : e=q*g^3 := (div_eq_iff (pow_ne_zero 3 ng)).mp (rfl : e/g^3=q)
  rw [ut,ax,eq] at two
  rw [ut,yv] at three
  rw [ut,yv,ax,eq] at cubic
  rw [ut,yv,eq] at defect
  have h2 : feed u*q=2*slope u*u^2*x:=by
    apply mul_left_cancel₀ (pow_ne_zero 6 ng)
    simp only [rawFeed,rawSlope,rawBeta] at two
    simp only [feed,slope,beta]
    linear_combination two
  have h3 : feed u*v=6*slope u*u^2*z:=by
    apply mul_left_cancel₀ (pow_ne_zero 5 ng)
    simp only [rawFeed,rawSlope,rawBeta] at three
    simp only [feed,slope,beta]
    linear_combination three
  have hc : u*v=4*u^2*x-q:=by
    apply mul_left_cancel₀ (pow_ne_zero 3 ng)
    linear_combination cubic
  have hd : 24*u^2*(2*u-1)*z=(3*u*(4+beta u)-4*beta u)*v-3*beta u*q:=by
    apply mul_left_cancel₀ (pow_ne_zero 5 ng)
    simp only [rawBeta] at defect
    simp only [beta]
    linear_combination defect
  obtain f|f:=four_equations (div_ne_zero nt ng) (div_ne_zero ne (pow_ne_zero 3 ng)) h2 h3 hc hd
  · exact Or.inl (by simpa only [one_mul] using (div_eq_iff ng).mp f)
  · exact Or.inr ((div_eq_iff ng).mp f)

end RKResearch.Certified.Graded.DelayedRatio
