module

public import RKQuietLivingQuarticTapeData
import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! # Exact degree-forty bivariate identity 1 -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.QuietLivingQuartic
open RKResearch.Certified.Arithmetic

open IntegerBivariateTape

private def combined : Tape := add (mul fWeight1 gateF) (mul pWeight1 gateP)

private def normalizedRows : Tape := combined.map IntegerTape.trim

private def expectedRows : Tape := norm1 :: List.replicate 9 []

private theorem normalized_rows : normalizedRows=expectedRows := by
  have leftLength : normalizedRows.length=10 := by decide +kernel
  have rightLength : expectedRows.length=10 := by decide +kernel
  apply List.ext_getElem?
  intro j
  by_cases low : j<10
  · interval_cases j <;> decide +kernel
  · rw [List.getElem?_eq_none (leftLength.symm ▸ Nat.le_of_not_lt low),
      List.getElem?_eq_none (rightLength.symm ▸ Nat.le_of_not_lt low)]

theorem norm1_identity :
    trim (add (mul fWeight1 gateF) (mul pWeight1 gateP))=trim [norm1] := by
  change trimRows normalizedRows=trim [norm1]
  rw [normalized_rows]
  decide +kernel

theorem norm1_evaluation_zero {R : Type*} [CommRing R] {x y : R}
    (f : evaluate x y gateF=0) (other : evaluate x y gateP=0) :
    IntegerTape.evaluate x norm1=0 := by
  have e := congrArg (evaluate x y) norm1_identity
  simpa only [evaluate_trim,evaluate_add,evaluate_mul,evaluate_constant,f,other,mul_zero,add_zero] using e.symm

#print axioms norm1_identity
#print axioms norm1_evaluation_zero

end RKResearch.Certified.Graded.ERK12.WidthEighteen.QuietLivingQuartic
