module

public import Init

/-! Scalar gates for the ten-label coprime adjacent-ghost reduction, not a
native derivation of the whole graded tableau atlas. -/

@[expose] public section
namespace RKResearch.ERK10AdjacentCoprimeTenClocks
open Lean.Grind
set_option linter.unusedSectionVars false
variable {K : Type} [CommRing K]

/-- Cleared three-position test for a vector with a common affine gain. -/
theorem secant (x y z U V W f g h a b : K)
    (hx : f=(a+b*x)*U) (hy : g=(a+b*y)*V) (hz : h=(a+b*z)*W) :
    (y-x)*h*U*V = (y-z)*f*V*W+(z-x)*g*U*W := by
  rw [hx,hy,hz]
  grind only

/-- Optional fourth-degree coarse test for four square-root amplitudes.
The linear signed equation, not its square alone, reconstructs the fit. -/
theorem squareBalance (a b c d : K) (join : a+b=c+d) :
    ((a^2+b^2-c^2-d^2)^2-4*a^2*b^2-4*c^2*d^2)^2 =
      64*a^2*b^2*c^2*d^2 := by
  have hd : d=a+b-c := by grind
  rw [hd]
  grind only

def f (x : K) : K := 3815194320*x^3-11358747330*x^2+27952797690*x+92343631
def g (x : K) : K := -38977698060*x^3+128478695244*x^2-267438667752*x-952526545
private def bezF (x : K) : K :=
  -387445380175087245487515900*x^2+1277689862733143291046733570*x-2661470259665661786948225434
private def bezG (x : K) : K :=
  -37923722726745178765654800*x^2+112965595431015164246133970*x-278139120863657665126488595

theorem headBezout (x : K) :
    bezF x*f x+bezG x*g x=19165068249557196400953623795143421 := by
  unfold bezF f bezG g
  grind only

theorem impossibleHead (x : K) (hf : f x=0) (hg : g x=0)
    (n : (19165068249557196400953623795143421 : K)≠0) : False := by
  apply n
  have h := headBezout x
  rw [hf,hg] at h
  calc
    _ = bezF x*0+bezG x*0 := h.symm
    _ = 0 := by grind only

end RKResearch.ERK10AdjacentCoprimeTenClocks
#print axioms RKResearch.ERK10AdjacentCoprimeTenClocks.secant
#print axioms RKResearch.ERK10AdjacentCoprimeTenClocks.squareBalance
#print axioms RKResearch.ERK10AdjacentCoprimeTenClocks.headBezout
#print axioms RKResearch.ERK10AdjacentCoprimeTenClocks.impossibleHead
