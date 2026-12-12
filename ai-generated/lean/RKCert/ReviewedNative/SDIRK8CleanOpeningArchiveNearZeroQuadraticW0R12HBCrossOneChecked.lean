module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HBCrossOneData

@[expose] public section

/-! One closed integer comparison at H.b radical limb 1.
The literal output has exactly 32 retained and 28 high slots;
the conditional read only assumes nilpotent time. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval)

theorem quadratic_w0_r12_h_b_one_literal_lengths :
    quadraticW0R12HBOneRemainder.length=32 ∧ quadraticW0R12HBOneCarry.length=28 :=
  ⟨rfl,rfl⟩

theorem quadratic_w0_r12_h_b_one_checked :
    quadraticW0R12HBOneLimbCheck quadraticW0R12HBOneBase quadraticW0R12HBOneRemainder
      quadraticW0R12HBOneCarry=true := by
  decide

theorem quadratic_w0_r12_h_b_one_remainder_read {R : Type*} [CommRing R] (t : R)
    (nil : t^32=0) :
    IntegerPolyRootReplay.Packing.read t quadraticW0R12HBOneExpr=
      eval quadraticW0R12HBOneRemainder t :=
  quadratic_w0_r12_h_b_one_read t quadraticW0R12HBOneBase quadraticW0R12HBOneRemainder
    quadraticW0R12HBOneCarry nil quadratic_w0_r12_h_b_one_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
