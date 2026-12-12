module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HBCrossTwoData

@[expose] public section

/-! Only H.b radical limb 2, with the exact padded 32+28
split and a conditional read using the shared H.b checker. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval)

theorem quadratic_w0_r12_h_b_two_literal_lengths :
    quadraticW0R12HBTwoRemainder.length=32 ∧ quadraticW0R12HBTwoCarry.length=28 :=
  ⟨rfl,rfl⟩

theorem quadratic_w0_r12_h_b_two_checked :
    quadraticW0R12HBLimbCheck 2 quadraticW0R12HBTwoBase quadraticW0R12HBTwoRemainder
      quadraticW0R12HBTwoCarry=true := by
  decide

theorem quadratic_w0_r12_h_b_two_remainder_read {R : Type*} [CommRing R] (t : R)
    (nil : t^32=0) :
    IntegerPolyRootReplay.Packing.read t (quadraticW0R12HBExpr 2)=
      eval quadraticW0R12HBTwoRemainder t :=
  quadratic_w0_r12_h_b_limb_read t 2 quadraticW0R12HBTwoBase quadraticW0R12HBTwoRemainder
    quadraticW0R12HBTwoCarry nil quadratic_w0_r12_h_b_two_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
