module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HQPrefix
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C1Support

@[expose] public section

/-! Only the radical limb one of stripped H dot Q in the
31-slot ring. No reflected equality is closed here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP eval)

def quadraticW0R12HQDotOneCheck (base : ℕ) (rem high : ZP) : Bool :=
  quadraticDotWidthLimbCheck 31 quadraticW0R12HQLeft quadraticW0R12HQRight 1 base rem high

theorem quadratic_w0_r12_hq_dot_one_syntax_width :
    quadraticC1ExprWidth (quadraticR0DotExpr quadraticW0R12HQLeft quadraticW0R12HQRight 1)=61 := rfl

theorem quadratic_w0_r12_hq_dot_one_data_width :
    (IntegerPolyRootReplay.Packing.data
      (quadraticR0DotExpr quadraticW0R12HQLeft quadraticW0R12HQRight 1)).length≤61 :=
  (quadratic_c1_expr_data_width _).trans (le_of_eq quadratic_w0_r12_hq_dot_one_syntax_width)

theorem quadratic_w0_r12_hq_dot_one_read {R : Type*} [CommRing R] (t : R)
    (base : ℕ) (rem high : ZP) (nil : t^31=0)
    (checked : quadraticW0R12HQDotOneCheck base rem high=true) :
    IntegerPolyRootReplay.Packing.read t
      (quadraticR0DotExpr quadraticW0R12HQLeft quadraticW0R12HQRight 1)=eval rem t :=
  quadratic_dot_width_limb_read t 31 quadraticW0R12HQLeft quadraticW0R12HQRight
    1 base rem high nil checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
