module

/-! Pivot-free multiplied moment gates and the exceptional earliest-clock
pivot. The paired numerical support, paid grades, and rational calculations
reducing the two slices are documented and replayed separately. -/@[expose] public section
namespace RKResearch.ERK11NonhalfNextFlag
open Lean.Grind

theorem twoMassEliminant {R : Type} [CommRing R]
    (r s a b f g m n : R) (hm : a*r+b*s=m) (hn : a*r^2+b*s^2=n)
    (h : a*f+b*g=0) :
    s*(s*m-n)*f+r*(n-r*m)*g=0 := by
  rw [← hm,← hn]
  calc
    _ = r*s*(s-r)*(a*f+b*g) := by grind
    _ = 0 := by rw [h]; grind

theorem linearQuadraticEliminant {R : Type} [CommRing R]
    (d S T a b s : R) (h : d*s^2-S*s+T=0) (p : a+b*s=0) :
    d*a^2+S*a*b+T*b^2=0 := by
  have ha : a= -b*s := by grind
  rw [ha]
  calc
    _ = b^2*(d*s^2-S*s+T) := by grind
    _ = 0 := by rw [h]; grind

theorem earliestPivotProduct {R : Type} [CommRing R] (r y t : R)
    (hP : 6*r^2-16*r+12-6*y^2=0)
    (hK : (t-2)*(6*r^2-16*r+12)+6*y*(3-2*r)-6*t*y^2=0) :
    6*y*(2*y+2*r-3)=0 := by
  have e : (t-2)*(6*r^2-16*r+12-6*y^2) -
      ((t-2)*(6*r^2-16*r+12)+6*y*(3-2*r)-6*t*y^2) =
      6*y*(2*y+2*r-3) := by grind
  rw [hP,hK] at e
  grind

theorem exceptionalClock {R : Type} [CommRing R] (r y : R)
    (hP : 6*r^2-16*r+12-6*y^2=0) (h : 2*y+2*r-3=0) :
    4*r=3 ∧ 4*y=3 := by
  have e : 4*r-3=2*(6*r^2-16*r+12-6*y^2)-3*(2*r-3-2*y)*(2*y+2*r-3) := by grind
  rw [hP,h] at e
  grind

end RKResearch.ERK11NonhalfNextFlag
#print axioms RKResearch.ERK11NonhalfNextFlag.twoMassEliminant
#print axioms RKResearch.ERK11NonhalfNextFlag.linearQuadraticEliminant
#print axioms RKResearch.ERK11NonhalfNextFlag.earliestPivotProduct
#print axioms RKResearch.ERK11NonhalfNextFlag.exceptionalClock
