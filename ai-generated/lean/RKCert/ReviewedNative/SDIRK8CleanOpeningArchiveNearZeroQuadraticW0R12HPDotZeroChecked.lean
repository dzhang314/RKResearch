module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HPDotZeroData

@[expose] public section

/-! One closed comparison for H dot P, radical limb 0, with
literal widths 32 and 28. No other comparison or residual. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval)

theorem quadratic_w0_r12_hp_dot_zero_syntax_width :
    quadraticC1ExprWidth (quadraticR0DotExpr quadraticW0R12HPLeft quadraticW0R12HPRight 0)=60 := rfl

theorem quadratic_w0_r12_hp_dot_zero_literal_lengths :
    quadraticW0R12HPDotZeroRemainder.length=32 ∧ quadraticW0R12HPDotZeroCarry.length=28 :=
  ⟨rfl,rfl⟩

theorem quadratic_w0_r12_hp_dot_zero_checked :
    quadraticDotWidthLimbCheck 32 quadraticW0R12HPLeft quadraticW0R12HPRight 0
      quadraticW0R12HPDotZeroBase quadraticW0R12HPDotZeroRemainder quadraticW0R12HPDotZeroCarry=true := by
  decide

theorem quadratic_w0_r12_hp_dot_zero_remainder_read {R : Type*} [CommRing R] (t : R)
    (nil : t^32=0) :
    IntegerPolyRootReplay.Packing.read t
      (quadraticR0DotExpr quadraticW0R12HPLeft quadraticW0R12HPRight 0)=
      eval quadraticW0R12HPDotZeroRemainder t :=
  quadratic_dot_width_limb_read t 32 quadraticW0R12HPLeft quadraticW0R12HPRight
    0 quadraticW0R12HPDotZeroBase quadraticW0R12HPDotZeroRemainder quadraticW0R12HPDotZeroCarry nil quadratic_w0_r12_hp_dot_zero_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
