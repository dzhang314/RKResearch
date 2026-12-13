module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HPDotTwoData

@[expose] public section

/-! One closed comparison for H dot P, radical limb 2, with
literal widths 32 and 28. No other comparison or residual. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval)

theorem quadratic_w0_r12_hp_dot_two_syntax_width :
    quadraticC1ExprWidth (quadraticR0DotExpr quadraticW0R12HPLeft quadraticW0R12HPRight 2)=60 := rfl

theorem quadratic_w0_r12_hp_dot_two_literal_lengths :
    quadraticW0R12HPDotTwoRemainder.length=32 ∧ quadraticW0R12HPDotTwoCarry.length=28 :=
  ⟨rfl,rfl⟩

theorem quadratic_w0_r12_hp_dot_two_checked :
    quadraticDotWidthLimbCheck 32 quadraticW0R12HPLeft quadraticW0R12HPRight 2
      quadraticW0R12HPDotTwoBase quadraticW0R12HPDotTwoRemainder quadraticW0R12HPDotTwoCarry=true := by
  decide

theorem quadratic_w0_r12_hp_dot_two_remainder_read {R : Type*} [CommRing R] (t : R)
    (nil : t^32=0) :
    IntegerPolyRootReplay.Packing.read t
      (quadraticR0DotExpr quadraticW0R12HPLeft quadraticW0R12HPRight 2)=
      eval quadraticW0R12HPDotTwoRemainder t :=
  quadratic_dot_width_limb_read t 32 quadraticW0R12HPLeft quadraticW0R12HPRight
    2 quadraticW0R12HPDotTwoBase quadraticW0R12HPDotTwoRemainder quadraticW0R12HPDotTwoCarry nil quadratic_w0_r12_hp_dot_two_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
