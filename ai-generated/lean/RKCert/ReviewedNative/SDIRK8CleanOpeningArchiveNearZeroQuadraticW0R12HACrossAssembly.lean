module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HCrossZeroChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HCrossOneChecked

@[expose] public section

/-! Conditional assembly of the two unpaid limbs of H.a, using
the paid zero and one reads. No arithmetic or new residual. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0R12HALimbCheck (j : Fin 4) (base : ℕ) (rem high : ZP) : Bool :=
  quadraticCrossWidthLimbCheck 32 base
    quadraticW0C0MassTape (quadraticTapePrefix 32 quadraticW0C3ClockRemainder)
    quadraticW0C0ClockTape (quadraticTapePrefix 32 quadraticW0C3MassRemainder) rem high j

def quadraticW0R12HATape (r2 r3 : ZP) : QuadraticTimeTapes :=
  ![quadraticW0R12HAZeroRemainder,quadraticW0R12HAOneRemainder,r2,r3]

theorem quadratic_w0_r12_h_a_read_of_rest {R : Type*} [CommRing R]
    (t z : R) (hz : z^4=10*z^2-1) (nil : t^32=0)
    (b2 b3 : ℕ) (r2 r3 h2 h3 : ZP)
    (c2 : quadraticW0R12HALimbCheck 2 b2 r2 h2=true)
    (c3 : quadraticW0R12HALimbCheck 3 b3 r3 h3=true) :
    quadraticTapeRead t z (quadraticW0R12HATape r2 r3)=
      quadraticTapeRead t z quadraticW0C0MassTape*quadraticTapeRead t z quadraticW0C3ClockRemainder-
        quadraticTapeRead t z quadraticW0C0ClockTape*quadraticTapeRead t z quadraticW0C3MassRemainder := by
  have e0:=quadratic_w0_r12_h_a_zero_remainder_read t nil
  have e1:=quadratic_w0_r12_h_a_one_remainder_read t nil
  have e2:=quadratic_cross_width_limb_read t 32 b2
    quadraticW0C0MassTape (quadraticTapePrefix 32 quadraticW0C3ClockRemainder)
    quadraticW0C0ClockTape (quadraticTapePrefix 32 quadraticW0C3MassRemainder) r2 h2 2 nil c2
  have e3:=quadratic_cross_width_limb_read t 32 b3
    quadraticW0C0MassTape (quadraticTapePrefix 32 quadraticW0C3ClockRemainder)
    quadraticW0C0ClockTape (quadraticTapePrefix 32 quadraticW0C3MassRemainder) r3 h3 3 nil c3
  have read:=quadratic_r0_cross_radical_read t z hz
    quadraticW0C0MassTape (quadraticTapePrefix 32 quadraticW0C3ClockRemainder)
    quadraticW0C0ClockTape (quadraticTapePrefix 32 quadraticW0C3MassRemainder)
  simp only [quadraticTapeRead,IntegerPolyRootReplay.Packing.data_eval,e0,e1,e2,e3] at read
  calc
    _=quadraticTapeRead t z quadraticW0C0MassTape*
        quadraticTapeRead t z (quadraticTapePrefix 32 quadraticW0C3ClockRemainder)-
      quadraticTapeRead t z quadraticW0C0ClockTape*
        quadraticTapeRead t z (quadraticTapePrefix 32 quadraticW0C3MassRemainder) := read
    _=_ := by
      rw [quadratic_tape_prefix_read_of_nil t z 32 quadraticW0C3ClockRemainder nil,
        quadratic_tape_prefix_read_of_nil t z 32 quadraticW0C3MassRemainder nil]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
