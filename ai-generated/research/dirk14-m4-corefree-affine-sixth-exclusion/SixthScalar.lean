module

public import Init

@[expose] public section
namespace RKResearch.DIRK14.M4.SixthScalar
open Lean.Grind
variable {R : Type} [CommRing R]

def A (l x : R) := 5*(l+5)*x-2*(l+15)
def B (l x : R) := -150*(l+5)*x^2+5*(35-l)*(l+5)*x+2*l*(l-35)
def T (l x : R) := l*(60*x+l-35)

theorem cross (l x : R) :
    -l*B l x-A l x*T l x=-30*l*(x-1)*(5*(l+5)*x+l-35) := by
  unfold A B T
  grind only

theorem repeat_contact (l : R) :
    -150*(l+5)*(2*(l+15))^2+5*(35-l)*(l+5)*(5*(l+5))*(2*(l+15))+
      2*l*(l-35)*(5*(l+5))^2 = -150*(l+5)*(3*l-5)^2 := by
  grind only

def Disc (a b c d : R) := b^2*c^2-4*a*c^3-4*b^3*d-27*a^2*d^2+18*a*b*c*d
theorem discr (l : R) :
    Disc (5*(l+1)*(3*l+5)*(4*l+5)) (-12*l*(3*l+5)*(4*l+5))
      (36*l^2*(3*l+5)) (-24*l^3) =
      25920*l^6*(l+5)^2*(3*l+5)^2*(4*l+5) := by
  unfold Disc
  grind only

theorem active_factor (a e f d k x C Q l : R)
    (h : a*((l*x+d)*C+(e*x+f)*Q)=(e*x+f)*(a*Q+k*x*C)) :
    (a*(l*x+d)-(e*x+f)*k*x)*C=0 := by
  calc
    _ = a*((l*x+d)*C+(e*x+f)*Q)-(e*x+f)*(a*Q+k*x*C) := by
          clear h
          grind only
    _ = 0 := by rw [h]; grind only
end RKResearch.DIRK14.M4.SixthScalar
#print axioms RKResearch.DIRK14.M4.SixthScalar.cross
#print axioms RKResearch.DIRK14.M4.SixthScalar.repeat_contact
#print axioms RKResearch.DIRK14.M4.SixthScalar.discr
#print axioms RKResearch.DIRK14.M4.SixthScalar.active_factor
