module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HCCrossThreeData

@[expose] public section

/-! Only H.c radical limb 3. The literal shape is a 32-slot
remainder and 28-slot high tape. No other numerical comparison. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval)

theorem quadratic_w0_r12_h_c_three_literal_lengths :
    quadraticW0R12HCThreeRemainder.length=32 ∧ quadraticW0R12HCThreeCarry.length=28 :=
  ⟨rfl,rfl⟩

theorem quadratic_w0_r12_h_c_three_checked :
    quadraticCrossWidthLimbCheck 32 quadraticW0R12HCThreeBase
      quadraticW0C0StrictTape (quadraticTapePrefix 32 quadraticW0C3MassRemainder)
      quadraticW0C0MassTape (quadraticTapePrefix 32 quadraticW0C3StrictRemainder)
      quadraticW0R12HCThreeRemainder quadraticW0R12HCThreeCarry 3=true := by
  decide

theorem quadratic_w0_r12_h_c_three_remainder_read {R : Type*} [CommRing R] (t : R)
    (nil : t^32=0) :
    IntegerPolyRootReplay.Packing.read t (quadraticR0CrossExpr
      quadraticW0C0StrictTape (quadraticTapePrefix 32 quadraticW0C3MassRemainder)
      quadraticW0C0MassTape (quadraticTapePrefix 32 quadraticW0C3StrictRemainder) 3)=
      eval quadraticW0R12HCThreeRemainder t :=
  quadratic_cross_width_limb_read t 32 quadraticW0R12HCThreeBase
    quadraticW0C0StrictTape (quadraticTapePrefix 32 quadraticW0C3MassRemainder)
    quadraticW0C0MassTape (quadraticTapePrefix 32 quadraticW0C3StrictRemainder)
    quadraticW0R12HCThreeRemainder quadraticW0R12HCThreeCarry 3 nil quadratic_w0_r12_h_c_three_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
