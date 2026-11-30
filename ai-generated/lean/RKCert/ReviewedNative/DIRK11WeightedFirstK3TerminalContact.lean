module

/-! Inverse-free scalar receipts for the genuine reverse-terminal K3 contact. -/@[expose] public section
namespace RKResearch.DIRK11WeightedFirstK3TerminalContact
open Lean.Grind
variable {R : Type} [CommRing R]

/-- The true terminal and first-ghost observations use one calibration,
without any inverse of the value at zero. -/
theorem common_calibration_wedge (a0 d0 ar dr eps : R)
    (h0 : d0=eps*a0) (hr : dr=eps*ar) :
    a0*dr-d0*ar=0 := by
  rw [h0,hr]; clear h0 hr; grind

/-- The inverse-free wedge has the exact anchored factor before even
using an actual first-ghost clock. -/
theorem anchored_wedge_factor (x a0 a1 a2 a3 d0 d1 d2 d3 : R) :
    a0*(d0+d1*x+d2*x^2+d3*x^3)-d0*(a0+a1*x+a2*x^2+a3*x^3) =
      x*((a0*d1-d0*a1)+(a0*d2-d0*a2)*x+(a0*d3-d0*a3)*x^2) := by
  grind

/-- If the two terminal coordinates vanish, each complementary
coefficient vanishes at an actual live multiplication determinant.
The formal projection retains this zero polynomial case. -/
theorem both_zero_retained (a0 d0 aj dj det inv q : R)
    (ha : a0=0) (hd : d0=0) (hi : inv*det=1)
    (hq : det*q=a0*dj-d0*aj) : q=0 := by
  have hq0 : det*q=0 := by
    rw [ha,hd] at hq
    clear ha hd hi
    grind
  calc
    _=(inv*det)*q := by rw [hi]; clear ha hd hi hq hq0; grind
    _=inv*(det*q) := by clear ha hd hi hq hq0; grind
    _=0 := by rw [hq0]; clear ha hd hi hq hq0; grind

/-- Both actual second placements remain in the cleared test.
A collision after reduction does not discard either one. -/
theorem both_second_placements
    (r s f1 f2 e0 e1 : R)
    (he : e0+e1*s=0) (hs : s=0 ∨ f1+f2*(s+r)=0) :
    e0*(f2*e0-e1*(f1+r*f2))=0 := by
  rcases hs with hs | hs
  · rw [hs] at he
    have hz : e0=0 := by grind
    rw [hz]
    clear he hs hz
    grind
  · have h : f1+r*f2=-(f2*s) := by grind
    rw [h]
    calc
      _=e0*f2*(e0+e1*s) := by clear he hs h; grind
      _=0 := by rw [he]; clear he hs h; grind

end RKResearch.DIRK11WeightedFirstK3TerminalContact
#print axioms RKResearch.DIRK11WeightedFirstK3TerminalContact.common_calibration_wedge
#print axioms RKResearch.DIRK11WeightedFirstK3TerminalContact.anchored_wedge_factor
#print axioms RKResearch.DIRK11WeightedFirstK3TerminalContact.both_zero_retained
#print axioms RKResearch.DIRK11WeightedFirstK3TerminalContact.both_second_placements
