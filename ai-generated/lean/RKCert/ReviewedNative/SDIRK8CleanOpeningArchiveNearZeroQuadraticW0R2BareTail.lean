module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2BareOne
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The common 29-slot signed bare r2 carry. Only exposed
syntax and its variable-ring read are introduced. Limb one
keeps its original checked source; no new closed arithmetic. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP eval shift eval_shift)
open IntegerPolyRootReplay.Packing (Expr equalCheck eq_of_packed)

def quadraticW0R2BareLimbExpr (j : Fin 4) : Expr :=
  .minus
    (quadraticTapeProductExpr quadraticW0R2AffineLiteral quadraticW0R2BareD j)
    (quadraticTapeProductExpr quadraticW0R2Guard29Literal quadraticW0R2BareHP j)

theorem quadratic_w0_r2_bare_limb_one_eq :
    quadraticW0R2BareLimbExpr 1=quadraticW0R2BareOneExpr := rfl

theorem quadratic_w0_r2_bare_limb_factor_expr (j : Fin 4) :
    quadraticW0R2BareLimbExpr j=
      .minus
        (quadraticTapeProductExpr quadraticW0R2AffineTape quadraticW0R2BareD j)
        (quadraticTapeProductExpr (quadraticW0R2GuardTape 29) quadraticW0R2BareHP j) := by
  simp only [quadraticW0R2BareLimbExpr,quadratic_w0_r2_affine_literal_eq,quadratic_w0_r2_guard29_literal_eq]

theorem quadratic_w0_r2_bare_limb_syntax_width (j : Fin 4) :
    quadraticC1ExprWidth (quadraticW0R2BareLimbExpr j)=57 := by
  fin_cases j <;> rfl

theorem quadratic_w0_r2_bare_limb_data_width (j : Fin 4) :
    (IntegerPolyRootReplay.Packing.data (quadraticW0R2BareLimbExpr j)).length≤57 :=
  (quadratic_c1_expr_data_width _).trans (le_of_eq (quadratic_w0_r2_bare_limb_syntax_width j))

def quadraticW0R2BareTailLimbCheck (j : Fin 4) (base : ℕ) (rem high : ZP) : Bool :=
  equalCheck base (quadraticW0R2BareLimbExpr j)
    (.plus (.atom rem) (.times (.atom (shift [1] 29)) (.atom high)))

theorem quadratic_w0_r2_bare_tail_limb_read {R : Type*} [CommRing R] (t : R) (j : Fin 4)
    (base : ℕ) (rem high : ZP) (nil : t^29=0)
    (checked : quadraticW0R2BareTailLimbCheck j base rem high=true) :
    IntegerPolyRootReplay.Packing.read t (quadraticW0R2BareLimbExpr j)=eval rem t := by
  have sh : eval (shift [1] 29) t=t^29 := by
    rw [eval_shift]
    simp [eval]
  have check : equalCheck base (quadraticW0R2BareLimbExpr j)
      (.plus (.atom rem) (.times (.atom (shift [1] 29)) (.atom high)))=true := checked
  have h:=eq_of_packed t check
  simpa only [IntegerPolyRootReplay.Packing.read,sh,nil,zero_mul,add_zero] using h

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
