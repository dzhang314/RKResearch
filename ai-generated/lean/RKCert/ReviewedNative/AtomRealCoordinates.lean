module

public import RKCert.ReviewedNative.IndexedRationalReceipt
public import RKCert.ReviewedNative.SDIRK9ActualRealParameters
import Mathlib.Tactic.Ring

@[expose] public section

/-! Rationally scaled cubic-over-univariate atoms and the real clock
certificate's two successive Horner evaluations use the same coefficients. -/
namespace RKResearch.Certified.AtomRealCoordinates

open IndexedBilinearReceipts SDIRK9ActualReal DirectedRatBox CubicTowerProductGate

def scaledRow (a : ℚ) (l : List ℤ) : List ℚ := l.map (fun c : ℤ => a*(c:ℚ))

theorem scaledRow_eval (t : ℚ) (l : List ℤ) (q : ℝ) :
    ratHorner (scaledRow t l) q=(t:ℝ)*IntegerPolyRootReplay.eval l q := by
  induction l with
  | nil => simp [scaledRow,ratHorner,horner,IntegerPolyRootReplay.eval]
  | cons a l ih =>
    change ((t*(a:ℚ):ℚ):ℝ)+q*ratHorner (scaledRow t l) q =
      (t:ℝ)*((a:ℝ)+q*IntegerPolyRootReplay.eval l q)
    rw [Rat.cast_mul,Rat.cast_intCast,ih]
    ring

def expanded (r : Ratio) (v : Atom) : Coeff :=
  let t := (r.numerator:ℚ)/((r.denominator:ℚ)*(v.denominator:ℚ))
  [scaledRow t v.a,scaledRow t v.b,scaledRow t v.c]

theorem real_expanded (r : Ratio) (v : Atom) (q z : ℝ) :
    realValue (expanded r v) q z=(r.numerator:ℝ)*v.value q z/(r.denominator:ℝ) := by
  simp only [expanded,realValue,List.map_cons,List.map_nil,horner,mul_zero,add_zero,scaledRow_eval,
    Rat.cast_intCast,Rat.cast_mul,Rat.cast_inv,Rat.cast_natCast,Atom.value,Atom.numer,div_eq_mul_inv,
    mul_inv_rev]
  ring

end RKResearch.Certified.AtomRealCoordinates
