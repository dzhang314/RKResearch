module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HBCrossOne
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Reuse the signed H.b width-32 checker on any radical index.
The structural bound concerns list lengths only, not the values
of any coefficients. The previously paid limb 1 is unchanged. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP eval)

def quadraticW0R12HBExpr (j : Fin 4) : IntegerPolyRootReplay.Packing.Expr :=
  quadraticR0CrossExpr
    quadraticW0C0ClockTape (quadraticTapePrefix 32 quadraticW0C3StrictRemainder)
    quadraticW0C0StrictTape (quadraticTapePrefix 32 quadraticW0C3ClockRemainder) j

def quadraticW0R12HBLimbCheck (j : Fin 4) (base : ℕ) (rem high : ZP) : Bool :=
  quadraticCrossWidthLimbCheck 32 base
    quadraticW0C0ClockTape (quadraticTapePrefix 32 quadraticW0C3StrictRemainder)
    quadraticW0C0StrictTape (quadraticTapePrefix 32 quadraticW0C3ClockRemainder) rem high j

theorem quadratic_w0_r12_h_b_check_one_eq (base : ℕ) (rem high : ZP) :
    quadraticW0R12HBLimbCheck 1 base rem high=quadraticW0R12HBOneLimbCheck base rem high := rfl

theorem quadratic_w0_r12_h_b_syntax_width (j : Fin 4) :
    quadraticC1ExprWidth (quadraticW0R12HBExpr j)=60 := by
  fin_cases j <;> rfl

theorem quadratic_w0_r12_h_b_data_width (j : Fin 4) :
    (IntegerPolyRootReplay.Packing.data (quadraticW0R12HBExpr j)).length≤60 :=
  (quadratic_c1_expr_data_width (quadraticW0R12HBExpr j)).trans
    (le_of_eq (quadratic_w0_r12_h_b_syntax_width j))

theorem quadratic_w0_r12_h_b_limb_read {R : Type*} [CommRing R]
    (t : R) (j : Fin 4) (base : ℕ) (rem high : ZP) (nil : t^32=0)
    (checked : quadraticW0R12HBLimbCheck j base rem high=true) :
    IntegerPolyRootReplay.Packing.read t (quadraticW0R12HBExpr j)=eval rem t :=
  quadratic_cross_width_limb_read t 32 base
    quadraticW0C0ClockTape (quadraticTapePrefix 32 quadraticW0C3StrictRemainder)
    quadraticW0C0StrictTape (quadraticTapePrefix 32 quadraticW0C3ClockRemainder) rem high j nil checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
