module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12DotCarry
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HACrossChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HBCrossChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HCCrossChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C1StrictChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C1MassChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C1ClockChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C1Support

@[expose] public section

/-! Fixed H dot P, radical limb 1 only. The paid H tapes are
all width 32, and P is the plain signed column with widths
29,28,28. No reflected comparison is closed here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP eval)

def quadraticW0R12HPLeft : Fin 3→QuadraticTimeTapes :=
  ![quadraticW0R12HACheckedTape,quadraticW0R12HBCheckedTape,quadraticW0R12HCCheckedTape]

def quadraticW0R12HPRight : Fin 3→QuadraticTimeTapes :=
  ![quadraticW0C1StrictTape,quadraticW0C1MassTape,quadraticW0C1ClockTape]

def quadraticW0R12HPDotOneCheck (base : ℕ) (rem high : ZP) : Bool :=
  quadraticDotWidthLimbCheck 32 quadraticW0R12HPLeft quadraticW0R12HPRight 1 base rem high

theorem quadratic_w0_r12_hp_dot_one_syntax_width :
    quadraticC1ExprWidth (quadraticR0DotExpr quadraticW0R12HPLeft quadraticW0R12HPRight 1)=60 := rfl

theorem quadratic_w0_r12_hp_dot_one_data_width :
    (IntegerPolyRootReplay.Packing.data
      (quadraticR0DotExpr quadraticW0R12HPLeft quadraticW0R12HPRight 1)).length≤60 :=
  (quadratic_c1_expr_data_width _).trans (le_of_eq quadratic_w0_r12_hp_dot_one_syntax_width)

theorem quadratic_w0_r12_hp_dot_one_read {R : Type*} [CommRing R] (t : R)
    (base : ℕ) (rem high : ZP) (nil : t^32=0)
    (checked : quadraticW0R12HPDotOneCheck base rem high=true) :
    IntegerPolyRootReplay.Packing.read t
      (quadraticR0DotExpr quadraticW0R12HPLeft quadraticW0R12HPRight 1)=eval rem t :=
  quadratic_dot_width_limb_read t 32 quadraticW0R12HPLeft quadraticW0R12HPRight
    1 base rem high nil checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
