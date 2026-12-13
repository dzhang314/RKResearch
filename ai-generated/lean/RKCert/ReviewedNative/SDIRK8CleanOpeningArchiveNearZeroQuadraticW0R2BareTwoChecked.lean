module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2BareTwoData

@[expose] public section

/-! One closed bare r2 comparison in radical limb 2, with
29 retained and 28 high slots. No scaled target is compared. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval)

theorem quadratic_w0_r2_bare_two_literal_lengths :
    quadraticW0R2BareTwoRemainder.length=29 ∧ quadraticW0R2BareTwoCarry.length=28 :=
  ⟨rfl,rfl⟩

theorem quadratic_w0_r2_bare_two_checked :
    quadraticW0R2BareTailLimbCheck 2 quadraticW0R2BareTwoBase quadraticW0R2BareTwoRemainder
      quadraticW0R2BareTwoCarry=true := by
  decide

theorem quadratic_w0_r2_bare_two_remainder_read {R : Type*} [CommRing R] (t : R) (nil : t^29=0) :
    IntegerPolyRootReplay.Packing.read t (quadraticW0R2BareLimbExpr 2)=
      eval quadraticW0R2BareTwoRemainder t :=
  quadratic_w0_r2_bare_tail_limb_read t 2 quadraticW0R2BareTwoBase quadraticW0R2BareTwoRemainder
    quadraticW0R2BareTwoCarry nil quadratic_w0_r2_bare_two_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
