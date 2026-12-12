module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HCrossOne
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C0StrictChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C3StrictChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C1Support

@[expose] public section

/-! The signed first pilot for H.b = U.c R.a - U.a R.c. It
uses one 28-slot front and one 29-slot front, each against the
32-slot rear prefix. No closed arithmetic check here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP eval)

def quadraticW0R12HBOneExpr : IntegerPolyRootReplay.Packing.Expr :=
  quadraticR0CrossExpr
    quadraticW0C0ClockTape (quadraticTapePrefix 32 quadraticW0C3StrictRemainder)
    quadraticW0C0StrictTape (quadraticTapePrefix 32 quadraticW0C3ClockRemainder) 1

def quadraticW0R12HBOneLimbCheck (base : ℕ) (rem high : ZP) : Bool :=
  quadraticCrossWidthLimbCheck 32 base
    quadraticW0C0ClockTape (quadraticTapePrefix 32 quadraticW0C3StrictRemainder)
    quadraticW0C0StrictTape (quadraticTapePrefix 32 quadraticW0C3ClockRemainder) rem high 1

theorem quadratic_w0_r12_h_b_one_syntax_width :
    quadraticC1ExprWidth quadraticW0R12HBOneExpr=60 := rfl

theorem quadratic_w0_r12_h_b_one_data_width :
    (IntegerPolyRootReplay.Packing.data quadraticW0R12HBOneExpr).length≤60 :=
  (quadratic_c1_expr_data_width quadraticW0R12HBOneExpr).trans
    (le_of_eq quadratic_w0_r12_h_b_one_syntax_width)

theorem quadratic_w0_r12_h_b_one_split_widths (p : ZP) (hw : p.length=60) :
    (p.take 32).length=32 ∧ (p.drop 32).length=28 := by
  rw [List.length_take,List.length_drop,hw]
  exact ⟨rfl,rfl⟩

theorem quadratic_w0_r12_h_b_one_read {R : Type*} [CommRing R]
    (t : R) (base : ℕ) (rem high : ZP) (nil : t^32=0)
    (checked : quadraticW0R12HBOneLimbCheck base rem high=true) :
    IntegerPolyRootReplay.Packing.read t quadraticW0R12HBOneExpr=eval rem t :=
  quadratic_cross_width_limb_read t 32 base
    quadraticW0C0ClockTape (quadraticTapePrefix 32 quadraticW0C3StrictRemainder)
    quadraticW0C0StrictTape (quadraticTapePrefix 32 quadraticW0C3ClockRemainder) rem high 1 nil checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
