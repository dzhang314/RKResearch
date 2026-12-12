module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1ColumnEntry
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Separate bounded integer coefficient carries for the unpaid
center-one coordinates in this column. No other scalar, cofactor,
or minor is evaluated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing NormalizedTable

def centerOneColumn0Residues : Fin 3→ZP := ![[157, 757, 581, 162, 762, 245, 582, 266, 251, 304, 896], [136, 211, 412, 1023, 168, 765, 770, 946, 1006, 270], [68, 554, 463, 856, 971, 641, 16, 404, 943, 135]]
private def centerOneColumn0Carries : Fin 3→ZP := ![[69, -3875, 87213, -977358, 5066058, -35875, -143754762, 782313434, -1937352301, 2349463216, -1175257216], [968, -45525, 825724, -6924873, 20053992, 89888805, -899348590, 2856638914, -4111297826, 2350514430], [484, -22278, 388615, -2991080, 5371619, 69967049, -521599856, 1526082356, -2094754073, 1175257215]]
private def centerOneColumn0Radices : Fin 3→ℕ := ![35184372088832, 70368744177664, 35184372088832]

private theorem centerOneColumn0_checks (j : Fin 3) :
    equalCheck (centerOneColumn0Radices j) (centerOneEntryExpr 0 j)
      (.plus (.atom (centerOneColumn0Residues j)) (.coeff 1031 (.atom (centerOneColumn0Carries j))))=true := by
  fin_cases j <;> decide

theorem actual_center_one_column_zero_residue {R : Type*} [CommRing R]
    (f : PointField→+*R) (g : R) (j : Fin 3) :
    normalizedEntry g (559:R) (1:R) 0 j=eval (centerOneColumn0Residues j) g :=
  actual_center_one_entry_of_carry f g 0 j (centerOneColumn0Residues j)
    (centerOneColumn0Carries j) (centerOneColumn0_checks j)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
