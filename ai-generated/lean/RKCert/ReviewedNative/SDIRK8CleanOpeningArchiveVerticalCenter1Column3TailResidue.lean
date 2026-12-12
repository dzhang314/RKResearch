module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1ColumnEntry
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Separate bounded integer coefficient carries for the unpaid
center-one coordinates in this column. No other scalar, cofactor,
or minor is evaluated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing NormalizedTable

def centerOneColumn3TailResidues : Fin 2→ZP := ![[0, 0, 964, 65, 541, 219, 182, 83], [0, 0, 906, 610, 672, 623, 42, 858]]
private def centerOneColumn3TailCarries : Fin 2→ZP := ![[0, 0, -2509387691848111388, 72920736364754970761, -806382420306081167291, 4242761132477518893171, -10630449804766913079322, 10653332874977526446507], [0, 0, -1463809486911398310, 40231199415656913394, -413255759702462072928, 1994997487814010121127, -4517655128648305391622, 4261333149991010578602]]
private def centerOneColumn3TailRadices : Fin 2→ℕ := ![309485009821345068724781056, 154742504910672534362390528]

private theorem centerOneColumn3Tail_checks (j : Fin 2) :
    equalCheck (centerOneColumn3TailRadices j) (centerOneEntryExpr 3 j.succ)
      (.plus (.atom (centerOneColumn3TailResidues j)) (.coeff 1031 (.atom (centerOneColumn3TailCarries j))))=true := by
  fin_cases j <;> decide

theorem actual_center_one_column_three_tail_residue {R : Type*} [CommRing R]
    (f : PointField→+*R) (g : R) (j : Fin 2) :
    normalizedEntry g (559:R) (1:R) 3 j.succ=eval (centerOneColumn3TailResidues j) g :=
  actual_center_one_entry_of_carry f g 3 j.succ (centerOneColumn3TailResidues j)
    (centerOneColumn3TailCarries j) (centerOneColumn3Tail_checks j)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
