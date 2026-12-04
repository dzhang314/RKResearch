module

public import RKCert.ReviewedNative.SDIRK8FourthOccupationCircuit

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied

open IntegerPolyRootReplay.Kronecker RegularClock KroneckerSource SmallProjectiveCubicCut

set_option maxRecDepth 2048 in
/-- The two off-diagonal coefficients agree only on the shared
opening. The fixed stride exceeds the respective diagonal degrees
12 and 11, and the signed coefficient bounds are below 2^48. -/
theorem strict_symmetry_check : check 13 (2^48) strictC.xz strictC.zx=true := by decide

set_option maxRecDepth 2048 in
theorem mixed_symmetry_check : check 13 (2^48) mixedC.xz mixedC.zx=true := by decide

private theorem reverse_eq {R : Type*} (r : Bi R) (h : r.xz=r.zx) : reverseClockBi r=r := by
  cases r with
  | mk a b c d =>
    change b=c at h
    cases h
    rfl

theorem shared_raw_reverse {R : Type*} [CommRing R] [Nontrivial R] (g u x : R) :
    rawFourthClockRow true g u u x=rawFourthClockRow false g u u x := by
  have r : (integralRows g u u 0).xz=(integralRows g u u 0).zx := by
    rw [←strictC_value]
    exact of_check g u strict_symmetry_check
  have t : (integralRows g u u 1).xz=(integralRows g u u 1).zx := by
    rw [←mixedC_value]
    exact of_check g u mixed_symmetry_check
  simp only [rawFourthClockRow,reverse_eq _ r,reverse_eq _ t]

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied
