module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HCCrossZeroChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HCCrossOneChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HCCrossTwoChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HCCrossThreeChecked

@[expose] public section

/-! The four separately checked H.c limbs in radical order.
The right side keeps exactly the same rear prefixes as the
checked arm-scaling theorem. No new integer computation. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

def quadraticW0R12HCCheckedTape : QuadraticTimeTapes :=
  ![quadraticW0R12HCZeroRemainder,quadraticW0R12HCOneRemainder,
    quadraticW0R12HCTwoRemainder,quadraticW0R12HCThreeRemainder]

theorem quadratic_w0_r12_h_c_prefix_read {R : Type*} [CommRing R] (t z : R)
    (hz : z^4=10*z^2-1) (nil : t^32=0) :
    quadraticTapeRead t z quadraticW0R12HCCheckedTape=
      quadraticTapeRead t z quadraticW0C0StrictTape*
        quadraticTapeRead t z (quadraticTapePrefix 32 quadraticW0C3MassRemainder)-
      quadraticTapeRead t z quadraticW0C0MassTape*
        quadraticTapeRead t z (quadraticTapePrefix 32 quadraticW0C3StrictRemainder) := by
  have e0:=quadratic_w0_r12_h_c_zero_remainder_read t nil
  have e1:=quadratic_w0_r12_h_c_one_remainder_read t nil
  have e2:=quadratic_w0_r12_h_c_two_remainder_read t nil
  have e3:=quadratic_w0_r12_h_c_three_remainder_read t nil
  simp only [quadraticW0R12HCOneExpr] at e1
  have read:=quadratic_r0_cross_radical_read t z hz
    quadraticW0C0StrictTape (quadraticTapePrefix 32 quadraticW0C3MassRemainder)
    quadraticW0C0MassTape (quadraticTapePrefix 32 quadraticW0C3StrictRemainder)
  simp only [quadraticTapeRead,IntegerPolyRootReplay.Packing.data_eval,e0,e1,e2,e3] at read
  exact read

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
