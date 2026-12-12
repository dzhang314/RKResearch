module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HCCrossZeroData

@[expose] public section

/-! Only H.c radical limb 0. The literal shape is a 32-slot
remainder and 28-slot high tape. No other numerical comparison. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval)

theorem quadratic_w0_r12_h_c_zero_literal_lengths :
    quadraticW0R12HCZeroRemainder.length=32 ∧ quadraticW0R12HCZeroCarry.length=28 :=
  ⟨rfl,rfl⟩

theorem quadratic_w0_r12_h_c_zero_checked :
    quadraticCrossWidthLimbCheck 32 quadraticW0R12HCZeroBase
      quadraticW0C0StrictTape (quadraticTapePrefix 32 quadraticW0C3MassRemainder)
      quadraticW0C0MassTape (quadraticTapePrefix 32 quadraticW0C3StrictRemainder)
      quadraticW0R12HCZeroRemainder quadraticW0R12HCZeroCarry 0=true := by
  decide

theorem quadratic_w0_r12_h_c_zero_remainder_read {R : Type*} [CommRing R] (t : R)
    (nil : t^32=0) :
    IntegerPolyRootReplay.Packing.read t (quadraticR0CrossExpr
      quadraticW0C0StrictTape (quadraticTapePrefix 32 quadraticW0C3MassRemainder)
      quadraticW0C0MassTape (quadraticTapePrefix 32 quadraticW0C3StrictRemainder) 0)=
      eval quadraticW0R12HCZeroRemainder t :=
  quadratic_cross_width_limb_read t 32 quadraticW0R12HCZeroBase
    quadraticW0C0StrictTape (quadraticTapePrefix 32 quadraticW0C3MassRemainder)
    quadraticW0C0MassTape (quadraticTapePrefix 32 quadraticW0C3StrictRemainder)
    quadraticW0R12HCZeroRemainder quadraticW0R12HCZeroCarry 0 nil quadratic_w0_r12_h_c_zero_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
