module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1OrdinaryAZRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1OmittedThreeExpr

@[expose] public section

/-! Compose the actual ordinary A and doubled Z fits with the
three-term omitted-row-three reader. Either the literal compact
suffix or a separately fitted suffix can be used. This is a
symbolic read of four times the minor, not a numerical residue. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open SmallProjectiveCubicCut
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def centerOneOmittedAExprs (C : Fin 4→Fin 3→ZP) (S : Fin 3→Expr) (i : Fin 3) : Expr :=
  centerOneOrdinaryAExpr (centerOneOrdinaryOpeningPairs (centerOneCompactRawThree C) i)
    (centerOneOrdinaryNodalOfColumnsExpr C S i)

def centerOneOmittedDoubleZExprs (C : Fin 4→Fin 3→ZP) (S : Fin 3→Expr) (i : Fin 3) : Expr :=
  centerOneOrdinaryDoubleZExpr (centerOneOrdinaryOpeningPairs (centerOneCompactRawThree C) i)
    (centerOneOrdinaryNodalOfColumnsExpr C S i)

def centerOneOmittedThreeOfColumnsExpr (C : Fin 4→Fin 3→ZP) (S : Fin 3→Expr) : Expr :=
  centerOneOmittedThreeExpr (centerOneOrdinaryOpeningPairs (centerOneCompactRawThree C))
    (centerOneOmittedAExprs C S) (centerOneOmittedDoubleZExprs C S)

variable {R : Type*} [CommRing R]

theorem actual_center_one_omitted_AZ_fits_of_suffix_reads (g : R) (C : Fin 4→Fin 3→ZP)
    (fit : CenterOneColumnFits g C) (S : Fin 3→Expr)
    (suffixRead : CenterOneSuffixReads g (archiveRawReducedDeck g (559:R) (1:R)) S) :
    CenterOneOmittedAFits g (centerOneOmittedAExprs C S) ∧
      CenterOneOmittedDoubleZFits g (centerOneOmittedDoubleZExprs C S) := by
  constructor
  · intro i
    exact (actual_center_one_ordinary_AZ_of_suffix_reads g C fit S suffixRead i).1
  · intro i
    exact (actual_center_one_ordinary_AZ_of_suffix_reads g C fit S suffixRead i).2

theorem actual_center_one_omitted_three_scaled_of_suffix_reads (g : R) (C : Fin 4→Fin 3→ZP)
    (fit : CenterOneColumnFits g C) (S : Fin 3→Expr)
    (suffixRead : CenterOneSuffixReads g (archiveRawReducedDeck g (559:R) (1:R)) S) :
    4*archiveCenterMinor (1:Fin 3) g (559:R) (1:R) ((3:Fin 4).succAbove)=
      Packing.read g (centerOneOmittedThreeOfColumnsExpr C S) := by
  obtain ⟨ha,hd⟩:=actual_center_one_omitted_AZ_fits_of_suffix_reads g C fit S suffixRead
  exact actual_center_one_omitted_three_scaled_of_fits g C fit
    (centerOneOmittedAExprs C S) (centerOneOmittedDoubleZExprs C S) ha hd

theorem actual_center_one_omitted_three_scaled_of_column_fit (g : R) (C : Fin 4→Fin 3→ZP)
    (fit : CenterOneColumnFits g C) :
    4*archiveCenterMinor (1:Fin 3) g (559:R) (1:R) ((3:Fin 4).succAbove)=
      Packing.read g (centerOneOmittedThreeOfColumnsExpr C
        (centerOneSuffixProducts C (centerOneCompactRawThree C))) :=
  actual_center_one_omitted_three_scaled_of_suffix_reads g C fit
    (centerOneSuffixProducts C (centerOneCompactRawThree C))
    (actual_center_one_suffix_products_of_fit g C fit)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
