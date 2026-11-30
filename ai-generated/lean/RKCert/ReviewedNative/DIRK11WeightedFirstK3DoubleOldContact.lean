module

/-! Inverse-free omitted old clock and first-ghost arithmetic receipts. -/@[expose] public section
namespace RKResearch.DIRK11WeightedFirstK3DoubleOldContact
open Lean.Grind
variable {R : Type} [CommRing R]

/-- When two actual old clocks share the same calibration, the genuine
quadratic remainder columns have this divided two-point wedge. -/
theorem quadratic_divided_pair (x y h0 h1 h2 d0 d1 d2 : R) :
    (h0+h1*x+h2*x^2)*(d0+d1*y+d2*y^2) -
      (d0+d1*x+d2*x^2)*(h0+h1*y+h2*y^2) =
      (y-x)*((h0*d1-d0*h1)+(x+y)*(h0*d2-d0*h2)+x*y*(h1*d2-d1*h2)) := by
  grind

/-- Package the selected unordered pair by its complementary old root. -/
theorem omitted_old_gate (x y xi s1 s2 w01 w02 w12 : R)
    (hs : x+y=-(s2+xi)) (hp : x*y=s1+s2*xi+xi^2)
    (hw : w01+(x+y)*w02+x*y*w12=0) :
    w01-(s2+xi)*w02+(s1+s2*xi+xi^2)*w12=0 := by
  rw [hs,hp] at hw
  grind

/-- A common exact root of the true cubic and double-contact linear
word forces the fixed (3,1) projection without inverting the leader. -/
theorem linear_first_ghost_resultant
    (r f0 f1 f2 f3 v0 v1 : R)
    (hf : f0+f1*r+f2*r^2+f3*r^3=0)
    (hv : v0+v1*r=0) :
    f0*v1^3-f1*v0*v1^2+f2*v0^2*v1-f3*v0^3=0 := by
  have hr : v0=-(v1*r) := by grind
  calc
    _=v1^3*(f0+f1*r+f2*r^2+f3*r^3) := by
      rw [hr]
      clear hf hv hr
      grind
    _=0 := by rw [hf]; grind

end RKResearch.DIRK11WeightedFirstK3DoubleOldContact
#print axioms RKResearch.DIRK11WeightedFirstK3DoubleOldContact.quadratic_divided_pair
#print axioms RKResearch.DIRK11WeightedFirstK3DoubleOldContact.omitted_old_gate
#print axioms RKResearch.DIRK11WeightedFirstK3DoubleOldContact.linear_first_ghost_resultant
