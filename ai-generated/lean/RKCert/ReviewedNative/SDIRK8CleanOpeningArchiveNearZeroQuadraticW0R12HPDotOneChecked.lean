module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HPDotOneData

@[expose] public section

/-! One closed comparison for H dot P, radical limb 1, with
literal widths 32 and 28. No other comparison or residual. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval)

theorem quadratic_w0_r12_hp_dot_one_literal_lengths :
    quadraticW0R12HPDotOneRemainder.length=32 ∧ quadraticW0R12HPDotOneCarry.length=28 :=
  ⟨rfl,rfl⟩

theorem quadratic_w0_r12_hp_dot_one_checked :
    quadraticW0R12HPDotOneCheck quadraticW0R12HPDotOneBase quadraticW0R12HPDotOneRemainder
      quadraticW0R12HPDotOneCarry=true := by
  decide

theorem quadratic_w0_r12_hp_dot_one_remainder_read {R : Type*} [CommRing R] (t : R)
    (nil : t^32=0) :
    IntegerPolyRootReplay.Packing.read t
      (quadraticR0DotExpr quadraticW0R12HPLeft quadraticW0R12HPRight 1)=
      eval quadraticW0R12HPDotOneRemainder t :=
  quadratic_w0_r12_hp_dot_one_read t quadraticW0R12HPDotOneBase quadraticW0R12HPDotOneRemainder
    quadraticW0R12HPDotOneCarry nil quadratic_w0_r12_hp_dot_one_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
