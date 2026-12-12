module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HCCrossOneData

@[expose] public section

/-! One closed integer comparison at H.c radical limb 1.
The literal output has exactly 32 retained and 28 high slots;
the conditional read only assumes nilpotent time. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval)

theorem quadratic_w0_r12_h_c_one_literal_lengths :
    quadraticW0R12HCOneRemainder.length=32 ∧ quadraticW0R12HCOneCarry.length=28 :=
  ⟨rfl,rfl⟩

theorem quadratic_w0_r12_h_c_one_checked :
    quadraticW0R12HCOneLimbCheck quadraticW0R12HCOneBase quadraticW0R12HCOneRemainder
      quadraticW0R12HCOneCarry=true := by
  decide

theorem quadratic_w0_r12_h_c_one_remainder_read {R : Type*} [CommRing R] (t : R)
    (nil : t^32=0) :
    IntegerPolyRootReplay.Packing.read t quadraticW0R12HCOneExpr=
      eval quadraticW0R12HCOneRemainder t :=
  quadratic_w0_r12_h_c_one_read t quadraticW0R12HCOneBase quadraticW0R12HCOneRemainder
    quadraticW0R12HCOneCarry nil quadratic_w0_r12_h_c_one_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
