module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1Column0Residue
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1Column1Residue
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1Column2Residue
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1Column3TailResidue
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1Column3AResidue
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Assemble the twelve already checked scalar reads of the actual
center-one columns. The pending generic compact cofactor collector
is not an import. No coefficient or cofactor is recomputed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open NormalizedTable IntegerPolyRootReplay

def centerOneColumn3Residues : Fin 3→ZP :=
  ![centerOneC3AResidue,centerOneColumn3TailResidues 0,centerOneColumn3TailResidues 1]

def centerOneAllColumnResidues (i : Fin 4) (j : Fin 3) : ZP :=
  ![centerOneColumn0Residues,centerOneColumn1Residues,
    centerOneColumn2Residues,centerOneColumn3Residues] i j

/-- Every coefficient list reads its original normalized entry,
under one and the same map from the oriented prime field. -/
theorem actual_center_one_all_entries {R : Type*} [CommRing R]
    (f : PointField→+*R) (g : R) (i : Fin 4) (j : Fin 3) :
    normalizedEntry g (559:R) (1:R) i j=eval (centerOneAllColumnResidues i j) g := by
  fin_cases i
  · exact actual_center_one_column_zero_residue f g j
  · exact actual_center_one_column_one_residue f g j
  · exact actual_center_one_column_two_residue f g j
  · fin_cases j
    · exact actual_center_one_c3_a_residue f g
    · exact actual_center_one_column_three_tail_residue f g (0:Fin 2)
    · exact actual_center_one_column_three_tail_residue f g (1:Fin 2)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
