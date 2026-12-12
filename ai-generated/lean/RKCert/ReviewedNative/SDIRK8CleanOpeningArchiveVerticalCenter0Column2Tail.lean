module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0Column0
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Exact scalar reads of only the two held b/c coordinates of column 2; the a read is not recomputed.
No raw cofactor or incidence determinant is computed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
open NormalizedTable IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def column2TailData : Fin 2→ZP := ![[3992576,-135840768,1775198208,-11139072000,33633976320,-40389672960],[1996288,-63924224,771635200,-4417093632,12011790336,-13463224320]]

private theorem column2Tail_checks (j : Fin 2) :
    equalCheck (2^128) (packedCenter0Entry 2 j.succ) (.atom (column2TailData j))=true := by
  fin_cases j <;> decide

theorem actual_center_zero_column_two_tail {R : Type*} [CommRing R] (g : R) (j : Fin 2) :
    normalizedEntry g (559:R) 0 2 j.succ=eval (column2TailData j) g :=
  exact_center_zero_entry_of_check g 2 j.succ (column2TailData j) (column2Tail_checks j)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
