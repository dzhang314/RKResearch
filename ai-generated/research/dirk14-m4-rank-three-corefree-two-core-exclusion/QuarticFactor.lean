module

public import Init

@[expose] public section
namespace RKResearch.DIRK14.M4.TwoCoreClosure
open Lean.Grind
variable {R : Type} [CommRing R]

set_option maxHeartbeats 2000000 in
theorem quadratic_remainder (f0 f1 f2 f3 f4 u v x : R) :
    f0+f1*x+f2*x^2+f3*x^3+f4*x^4 =
      (x^2+u*x+v)*(f4*x^2+(f3-f4*u)*x+(f2-f3*u+f4*(u^2-v)))+
      (f0-f2*v+f3*u*v+f4*(v^2-u^2*v))+
      (f1-f2*u+f3*(u^2-v)+f4*(-u^3+2*u*v))*x := by
  grind only

theorem signed_contact (d b w j s : R) (h : d=b-w) :
    d*j*s-b*j*s= -w*j*s := by
  rw [h]
  grind only

end RKResearch.DIRK14.M4.TwoCoreClosure
#print axioms RKResearch.DIRK14.M4.TwoCoreClosure.quadratic_remainder
#print axioms RKResearch.DIRK14.M4.TwoCoreClosure.signed_contact

end
