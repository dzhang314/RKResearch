module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1ColumnEntry
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Separate bounded integer coefficient carries for the unpaid
center-one coordinates in this column. No other scalar, cofactor,
or minor is evaluated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing NormalizedTable

def centerOneColumn1Residues : Fin 3→ZP := ![[744, 498, 915, 685, 79, 520, 604, 677, 752, 476, 498], [106, 818, 892, 707, 782, 720, 301, 990, 861, 35], [53, 1, 571, 969, 749, 345, 404, 773, 727, 533]]
private def centerOneColumn1Carries : Fin 3→ZP := ![[-3734207874773976, 209396878300145154, -4718328652216081685, 52937082773383835989, -274908520730223662969, 5830810199612843080, 7780120091348719522876, -42419091485462880538867, 105170710085934633596528, -127668371473150717104196, 63919997249865158679042], [-52278910246835654, 2460764866667708738, -44683478051546298788, 375282621331262516123, -1090679273581221367042, -4850494431540249731760, 48731184638924711293909, -155024179967723276456370, 223376744321368854868869, -127839994499730317358085], [-26139455123417827, 1204102359554035273, -21027726760483041069, 162096785113269238353, -293047339679450258539, -3781318064079164557215, 28263495414764193827636, -82810183303721176888723, 113807597200574626040143, -63919997249865158679043]]
private def centerOneColumn1Radices : Fin 3→ℕ := ![2475880078570760549798248448, 4951760157141521099596496896, 2475880078570760549798248448]

private theorem centerOneColumn1_checks (j : Fin 3) :
    equalCheck (centerOneColumn1Radices j) (centerOneEntryExpr 1 j)
      (.plus (.atom (centerOneColumn1Residues j)) (.coeff 1031 (.atom (centerOneColumn1Carries j))))=true := by
  fin_cases j <;> decide

theorem actual_center_one_column_one_residue {R : Type*} [CommRing R]
    (f : PointField→+*R) (g : R) (j : Fin 3) :
    normalizedEntry g (559:R) (1:R) 1 j=eval (centerOneColumn1Residues j) g :=
  actual_center_one_entry_of_carry f g 1 j (centerOneColumn1Residues j)
    (centerOneColumn1Carries j) (centerOneColumn1_checks j)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
