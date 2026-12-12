module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1ColumnEntry
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Separate bounded integer coefficient carries for the unpaid
center-one coordinates in this column. No other scalar, cofactor,
or minor is evaluated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing NormalizedTable

def centerOneColumn2Residues : Fin 3→ZP := ![[0, 0, 544, 593, 918, 364, 851, 431, 269], [0, 0, 342, 674, 587, 520, 680, 493], [0, 0, 715, 118, 1001, 352, 265, 1022]]
private def centerOneColumn2Carries : Fin 3→ZP := ![[0, 0, 3872, -139495, 2023878, -14897204, 58692779, -117455641, 97938101], [0, 0, 46470, -1348558, 14891363, -78236600, 195736040, -195876203], [0, 0, 27107, -744026, 7631729, -36789152, 83186065, -78350482]]
private def centerOneColumn2Radices : Fin 3→ℕ := ![2199023255552, 4398046511104, 2199023255552]

private theorem centerOneColumn2_checks (j : Fin 3) :
    equalCheck (centerOneColumn2Radices j) (centerOneEntryExpr 2 j)
      (.plus (.atom (centerOneColumn2Residues j)) (.coeff 1031 (.atom (centerOneColumn2Carries j))))=true := by
  fin_cases j <;> decide

theorem actual_center_one_column_two_residue {R : Type*} [CommRing R]
    (f : PointField→+*R) (g : R) (j : Fin 3) :
    normalizedEntry g (559:R) (1:R) 2 j=eval (centerOneColumn2Residues j) g :=
  actual_center_one_entry_of_carry f g 2 j (centerOneColumn2Residues j)
    (centerOneColumn2Carries j) (centerOneColumn2_checks j)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
