module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HPDotThreeData

@[expose] public section

/-! One closed comparison for H dot P, radical limb 3, with
literal widths 32 and 28. No other comparison or residual. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval)

theorem quadratic_w0_r12_hp_dot_three_syntax_width :
    quadraticC1ExprWidth (quadraticR0DotExpr quadraticW0R12HPLeft quadraticW0R12HPRight 3)=60 := rfl

theorem quadratic_w0_r12_hp_dot_three_literal_lengths :
    quadraticW0R12HPDotThreeRemainder.length=32 ∧ quadraticW0R12HPDotThreeCarry.length=28 :=
  ⟨rfl,rfl⟩

theorem quadratic_w0_r12_hp_dot_three_checked :
    quadraticDotWidthLimbCheck 32 quadraticW0R12HPLeft quadraticW0R12HPRight 3
      quadraticW0R12HPDotThreeBase quadraticW0R12HPDotThreeRemainder quadraticW0R12HPDotThreeCarry=true := by
  decide

theorem quadratic_w0_r12_hp_dot_three_remainder_read {R : Type*} [CommRing R] (t : R)
    (nil : t^32=0) :
    IntegerPolyRootReplay.Packing.read t
      (quadraticR0DotExpr quadraticW0R12HPLeft quadraticW0R12HPRight 3)=
      eval quadraticW0R12HPDotThreeRemainder t :=
  quadratic_dot_width_limb_read t 32 quadraticW0R12HPLeft quadraticW0R12HPRight
    3 quadraticW0R12HPDotThreeBase quadraticW0R12HPDotThreeRemainder quadraticW0R12HPDotThreeCarry nil quadratic_w0_r12_hp_dot_three_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
