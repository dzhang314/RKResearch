module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2TapePrefix
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2FactorBankChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C1Support

@[expose] public section

/-! Only the W=0 r2 bare difference, radical limb 1. Its
positive and negative products have the already checked
signed inputs. No closed arithmetic, target or other limb. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP eval shift eval_shift)
open IntegerPolyRootReplay.Packing (Expr equalCheck eq_of_packed)

def quadraticW0R2BareOneExpr : Expr :=
  .minus
    (quadraticTapeProductExpr quadraticW0R2AffineLiteral quadraticW0R2BareD 1)
    (quadraticTapeProductExpr quadraticW0R2Guard29Literal quadraticW0R2BareHP 1)

theorem quadratic_w0_r2_bare_one_factor_expr :
    quadraticW0R2BareOneExpr=
      .minus
        (quadraticTapeProductExpr quadraticW0R2AffineTape quadraticW0R2BareD 1)
        (quadraticTapeProductExpr (quadraticW0R2GuardTape 29) quadraticW0R2BareHP 1) := by
  simp only [quadraticW0R2BareOneExpr,quadratic_w0_r2_affine_literal_eq,quadratic_w0_r2_guard29_literal_eq]

theorem quadratic_w0_r2_bare_one_fold :
    quadraticW0R2BareOneExpr=
      .minus
        (.minus (quadraticRawTapeProduct quadraticW0R2AffineLiteral quadraticW0R2BareD 1)
          (quadraticRawTapeProduct quadraticW0R2AffineLiteral quadraticW0R2BareD 5))
        (.minus (quadraticRawTapeProduct quadraticW0R2Guard29Literal quadraticW0R2BareHP 1)
          (quadraticRawTapeProduct quadraticW0R2Guard29Literal quadraticW0R2BareHP 5)) := rfl

theorem quadratic_w0_r2_bare_one_syntax_width :
    quadraticC1ExprWidth quadraticW0R2BareOneExpr=57 := rfl

theorem quadratic_w0_r2_bare_one_data_width :
    (IntegerPolyRootReplay.Packing.data quadraticW0R2BareOneExpr).length≤57 :=
  (quadratic_c1_expr_data_width _).trans (le_of_eq quadratic_w0_r2_bare_one_syntax_width)

def quadraticW0R2BareOneLimbCheck (base : ℕ) (rem high : ZP) : Bool :=
  equalCheck base quadraticW0R2BareOneExpr
    (.plus (.atom rem) (.times (.atom (shift [1] 29)) (.atom high)))

theorem quadratic_w0_r2_bare_one_carry_read {R : Type*} [CommRing R] (t : R)
    (base : ℕ) (rem high : ZP) (nil : t^29=0)
    (checked : quadraticW0R2BareOneLimbCheck base rem high=true) :
    IntegerPolyRootReplay.Packing.read t quadraticW0R2BareOneExpr=eval rem t := by
  have sh : eval (shift [1] 29) t=t^29 := by
    rw [eval_shift]
    simp [eval]
  have check : equalCheck base quadraticW0R2BareOneExpr
      (.plus (.atom rem) (.times (.atom (shift [1] 29)) (.atom high)))=true := checked
  have h:=eq_of_packed t check
  simpa only [IntegerPolyRootReplay.Packing.read,sh,nil,zero_mul,add_zero] using h

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
