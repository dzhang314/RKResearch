module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0Column0
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Exact scalar reads of the three coordinates of column 3.
No raw cofactor or incidence determinant is computed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
open NormalizedTable IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def column3Data : Fin 3→ZP := ![[-15399873275567874048,647954500251848380416,-11034978858465091919872,96241497897035447943168,-453406740701164043329536,1096392582294587778170880,-1098358619410182976634880],[-215598225857950236672,7345417373984277762048,-96129654996765603053568,604075188658702707867648,-1826665624785781230796800,2196717238820365953269760],[-107799112928975118336,3456530549795189809152,-41783448012894593847296,239526769540658492325888,-652324407791619148185600,732239079606788651089920]]

private theorem column3_checks (j : Fin 3) :
    equalCheck (2^128) (packedCenter0Entry 3 j) (.atom (column3Data j))=true := by
  fin_cases j <;> decide

theorem actual_center_zero_column_three {R : Type*} [CommRing R] (g : R) (j : Fin 3) :
    normalizedEntry g (559:R) 0 3 j=eval (column3Data j) g :=
  exact_center_zero_entry_of_check g 3 j (column3Data j) (column3_checks j)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
