module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HBCrossZeroChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HBCrossOneChecked

@[expose] public section

/-! Conditional H.b assembly from the two paid initial limbs and
two explicit check premises. Nothing closed is decided here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0R12HBTape (r2 r3 : ZP) : QuadraticTimeTapes :=
  ![quadraticW0R12HBZeroRemainder,quadraticW0R12HBOneRemainder,r2,r3]

theorem quadratic_w0_r12_h_b_read_of_rest {R : Type*} [CommRing R]
    (t z : R) (hz : z^4=10*z^2-1) (nil : t^32=0)
    (b2 b3 : ℕ) (r2 r3 h2 h3 : ZP)
    (c2 : quadraticW0R12HBLimbCheck 2 b2 r2 h2=true)
    (c3 : quadraticW0R12HBLimbCheck 3 b3 r3 h3=true) :
    quadraticTapeRead t z (quadraticW0R12HBTape r2 r3)=
      quadraticTapeRead t z quadraticW0C0ClockTape*quadraticTapeRead t z quadraticW0C3StrictRemainder-
        quadraticTapeRead t z quadraticW0C0StrictTape*quadraticTapeRead t z quadraticW0C3ClockRemainder := by
  have e0:=quadratic_w0_r12_h_b_zero_remainder_read t nil
  have e1:=quadratic_w0_r12_h_b_one_remainder_read t nil
  have e2:=quadratic_w0_r12_h_b_limb_read t 2 b2 r2 h2 nil c2
  have e3:=quadratic_w0_r12_h_b_limb_read t 3 b3 r3 h3 nil c3
  simp only [quadraticW0R12HBExpr] at e0 e2 e3
  simp only [quadraticW0R12HBOneExpr] at e1
  have read:=quadratic_r0_cross_radical_read t z hz
    quadraticW0C0ClockTape (quadraticTapePrefix 32 quadraticW0C3StrictRemainder)
    quadraticW0C0StrictTape (quadraticTapePrefix 32 quadraticW0C3ClockRemainder)
  simp only [quadraticTapeRead,IntegerPolyRootReplay.Packing.data_eval,e0,e1,e2,e3] at read
  calc
    _=quadraticTapeRead t z quadraticW0C0ClockTape*
        quadraticTapeRead t z (quadraticTapePrefix 32 quadraticW0C3StrictRemainder)-
      quadraticTapeRead t z quadraticW0C0StrictTape*
        quadraticTapeRead t z (quadraticTapePrefix 32 quadraticW0C3ClockRemainder) := read
    _=_ := by
      rw [quadratic_tape_prefix_read_of_nil t z 32 quadraticW0C3StrictRemainder nil,
        quadratic_tape_prefix_read_of_nil t z 32 quadraticW0C3ClockRemainder nil]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
