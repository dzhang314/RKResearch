module

public import RKNoUnitCubicMomentTapeData
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

@[expose] public section

/-! # Exact four-coefficient quotient reduction -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.NoUnitCubic
open RKResearch.Certified.Arithmetic.IntegerTape
open RKResearch.Certified.Arithmetic.Quartic
open scoped Matrix

theorem g_exact_2 : (fun i=>trim (gComputed2 i))=gExact2 := by
  funext i
  fin_cases i <;> decide

#print axioms g_exact_2

end RKResearch.Certified.Graded.ERK12.WidthEighteen.NoUnitCubic
