module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1RawR0Residue
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1RawR1Residue
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1RawR2Residue
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The three already checked actual center-one raw cofactors,
indexed in the stock order. This only collects the paid reads,
without a fourth cofactor or a complement-root premise. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open NormalizedTable IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def centerOnePaidRawResidues : Fin 3→ZP :=
  ![centerOneR0Residue,centerOneR1Residue,centerOneR2Residue]

def centerOnePaidRawExpr (i : Fin 3) : Expr :=
  .atom (centerOnePaidRawResidues i)

variable {R : Type*} [CommRing R]

theorem actual_center_one_paid_raw_residue (f : PointField→+*R) (g : R) (i : Fin 3) :
    archiveRawNormalizedR g (559:R) (1:R) i.castSucc=eval (centerOnePaidRawResidues i) g := by
  fin_cases i
  · exact actual_center_one_raw_r0_residue f g
  · exact actual_center_one_raw_r1_residue f g
  · exact actual_center_one_raw_r2_residue f g

theorem actual_center_one_paid_raw_expr (f : PointField→+*R) (g : R) (i : Fin 3) :
    archiveRawNormalizedR g (559:R) (1:R) i.castSucc=Packing.read g (centerOnePaidRawExpr i) :=
  actual_center_one_paid_raw_residue f g i

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
