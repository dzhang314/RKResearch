module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HBCrossZeroData

@[expose] public section

/-! Only H.b radical limb 0, with the exact padded 32+28
split and a conditional read using the shared H.b checker. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval)

theorem quadratic_w0_r12_h_b_zero_literal_lengths :
    quadraticW0R12HBZeroRemainder.length=32 ∧ quadraticW0R12HBZeroCarry.length=28 :=
  ⟨rfl,rfl⟩

theorem quadratic_w0_r12_h_b_zero_checked :
    quadraticW0R12HBLimbCheck 0 quadraticW0R12HBZeroBase quadraticW0R12HBZeroRemainder
      quadraticW0R12HBZeroCarry=true := by
  decide

theorem quadratic_w0_r12_h_b_zero_remainder_read {R : Type*} [CommRing R] (t : R)
    (nil : t^32=0) :
    IntegerPolyRootReplay.Packing.read t (quadraticW0R12HBExpr 0)=
      eval quadraticW0R12HBZeroRemainder t :=
  quadratic_w0_r12_h_b_limb_read t 0 quadraticW0R12HBZeroBase quadraticW0R12HBZeroRemainder
    quadraticW0R12HBZeroCarry nil quadratic_w0_r12_h_b_zero_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
