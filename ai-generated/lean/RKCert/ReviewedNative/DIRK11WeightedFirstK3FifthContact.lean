module

/-! Cleared scalar guards for the weighted-first K3 later fifth-clock alias. -/@[expose] public section
namespace RKResearch.DIRK11WeightedFirstK3FifthContact
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Two distinct physical rows use the same calibrated epsilon.
This contact projection does not invert the fifth weight or its ratio. -/
theorem later_contact_projection
    (d h eps o k a : R)
    (ha : d=eps*h) (hr : o-k=eps*a) :
    h*(o-k)-d*a=0 := by
  rw [ha,hr]
  clear ha hr
  grind

/-- The degree-four Volterra relation in a completely cleared common
scale. The only error term is the displayed monic-driver cubic relation
(with a factor 2 kept to avoid ring denominators). -/
theorem cleared_formal_anchor (x p s0 s1 s2 : R) :
    let D := p+6
    let L := p^2*(s2-p)-D*s0
    let hatB := (3*L-p^3)*x-p*D*s0
    let Pi := x*(D*x^2+p*D*x+p^2)
    let R0 := x*(x^3+s2*x^2+s1*x+s0)
    let pc := 2*p^3+(s1-3*s2-s0)*p^2+(6*s1-9*s0)*p-18*s0
    L*(3*D*x^4+4*p*D*x^3+6*p^2*x^2)-hatB*Pi-D*p^3*R0 =
      -p^2*pc*x^2 := by
  dsimp
  grind

/-- At H-loss the source polynomial has the claimed visible cubic
factor in the four-sample algebra. -/
theorem lost_H_source_factor (x p D t q s pi b : R)
    (hs : s=(x+t)*q) (hp : pi=D*x*q)
    (hb : b=-(p^3*(1+t))) :
    b*pi+D*p^3*s=D*p^3*t*(1-x)*q := by
  rw [hs,hp,hb]
  clear hs hp hb
  grind

/-- At fourth-fit guard loss only the old cubic remains. -/
theorem lost_b_source_factor (p D s pi b : R) (hb : b=0) :
    b*pi+D*p^3*s=D*p^3*s := by rw [hb]; grind

end RKResearch.DIRK11WeightedFirstK3FifthContact

#print axioms RKResearch.DIRK11WeightedFirstK3FifthContact.later_contact_projection
#print axioms RKResearch.DIRK11WeightedFirstK3FifthContact.cleared_formal_anchor
#print axioms RKResearch.DIRK11WeightedFirstK3FifthContact.lost_H_source_factor
#print axioms RKResearch.DIRK11WeightedFirstK3FifthContact.lost_b_source_factor
