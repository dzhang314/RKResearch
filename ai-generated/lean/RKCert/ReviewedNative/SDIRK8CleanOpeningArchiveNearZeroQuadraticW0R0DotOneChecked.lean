module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DotOneData

@[expose] public section

/-! One separately checked bare determinant dot radical limb (1). -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval)

theorem quadratic_w0_r0_dot_one_checked :
    quadraticW0R0DotLimbCheck 1 quadraticW0R0DotOneBase
      quadraticW0R0DotOneRemainder quadraticW0R0DotOneCarry=true := by
  decide

theorem quadratic_w0_r0_dot_one_read {R : Type*} [CommRing R] (t : R) (nil : t^33=0) :
    IntegerPolyRootReplay.Packing.read t
      (quadraticR0DotExpr quadraticW0R0DotLeft quadraticW0R0DotRight 1)=
        eval quadraticW0R0DotOneRemainder t :=
  quadratic_r0_dot_limb_read t quadraticW0R0DotLeft quadraticW0R0DotRight 1
    quadraticW0R0DotOneBase quadraticW0R0DotOneRemainder quadraticW0R0DotOneCarry nil
    quadratic_w0_r0_dot_one_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
