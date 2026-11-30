module

public import Init

@[expose] public section
namespace RKResearch.DIRK14.M4.CleanChronology
open Lean.Grind

variable {K : Type} [CommRing K]
def f (a b x : K) := 3*x^4-4*(a+b)*x^3+6*a*b*x^2
def g (a b c x : K) :=
    12*x^5-15*(a+b+c)*x^4+20*(a*b+a*c+b*c)*x^3-30*a*b*c*x^2
def t (a b c : K) := c*(a^2+b^2-4*a*b)+a*b*(a+b)

theorem quadratic (a b c : K) :
    t a b c=(b+c)*a^2+(b^2-4*b*c)*a+b^2*c := by unfold t; grind only

theorem first_eval (a b : K) : f a b a = -(a^3)*(a-2*b) := by unfold f; grind only
theorem second_eval (a b : K) : f a b b = b^3*(2*a-b) := by unfold f; grind only

theorem affine_cross (a b fa fb ga gb m n : K)
    (ha : ga=fa*(m+n*a)) (hb : gb=fb*(m+n*b)) :
    b*ga*fb-a*gb*fa=(b-a)*fa*fb*m := by rw [ha,hb]; grind only

theorem norm_root (u v w x r s : K)
    (hp : u*x^2 + v*x + w = 0) (hr : r+s*x=0) :
    u*r^2-v*r*s+w*s^2=0 := by
  have hs : r = -s*x := by grind only
  rw [hs]
  have h : u*(-s*x)^2-v*(-s*x)*s+w*s^2=(u*x^2+v*x+w)*s^2 := by grind only
  rw [h,hp]
  grind only
end RKResearch.DIRK14.M4.CleanChronology
#print axioms RKResearch.DIRK14.M4.CleanChronology.quadratic
#print axioms RKResearch.DIRK14.M4.CleanChronology.affine_cross
#print axioms RKResearch.DIRK14.M4.CleanChronology.norm_root
