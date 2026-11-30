module

public import Init

@[expose] public section
namespace RKResearch.DIRK14.M4.NoPole
open Lean.Grind
variable {R : Type} [CommRing R]

theorem paid_head_shape (l r k p m s e : R)
    (h : m*l^2*k+p*s=0) (hR : r=l*k+e*p) :
    m*l*r = p*(m*e*l-s) := by
  rw [hR]
  calc
    _ = m*l^2*k+p*s+p*(m*e*l-s) := by clear h; grind only
    _ = _ := by rw [h]; grind only

theorem parameter_inverse (r u f g f₀ t d : R)
    (hf : f-f₀=(u-r)*g) (hz : f=0) (ht : d*f₀=t) :
    ((r-u)*d)*g=t := by
  calc
    _ = -d*((u-r)*g) := by clear hf hz ht; grind only
    _ = -d*(f-f₀) := by rw [←hf]
    _ = t := by rw [hz,←ht]; grind only

end RKResearch.DIRK14.M4.NoPole
#print axioms RKResearch.DIRK14.M4.NoPole.paid_head_shape
#print axioms RKResearch.DIRK14.M4.NoPole.parameter_inverse

end
