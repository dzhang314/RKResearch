module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0ColumnCollect

@[expose] public section

/-! Read the one additional centered cofactor from the twelve
already paid column literals. No centered determinant or
coefficient arithmetic is newly evaluated here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
open SmallProjectiveCubicCut ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveIntegerWedge NormalizedTable
open VerticalCenter2Coefficients (smallCoeffs eval_small_coeffs)
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {R : Type*} [CommRing R]

def compactFourth : Expr :=
  .coeff (-1) (determinantExpr (compactColumn 0) (compactColumn 1) (compactColumn 2))

theorem actual_center_zero_compact_fourth (g : R) :
    archiveRawNormalizedR g (559:R) 0 3=Packing.read g compactFourth := by
  have read : Packing.read g (determinantExpr (compactColumn 0) (compactColumn 1) (compactColumn 2))=
      Segre.det (readColumn g (compactColumn 0)) (readColumn g (compactColumn 1))
        (readColumn g (compactColumn 2)) := rfl
  change -Segre.det (normalized g (559:R) (0:R) 0) (normalized g (559:R) (0:R) 1)
      (normalized g (559:R) (0:R) 2)=
    ((-1:ℤ):R)*Packing.read g (determinantExpr (compactColumn 0) (compactColumn 1) (compactColumn 2))
  simp only [read,actual_center_zero_compact_column,Int.cast_neg,Int.cast_one,neg_one_mul]

def rawCenter0FourthResidue : ZP := smallCoeffs (Packing.data compactFourth)

theorem actual_center_zero_fourth_residue (f : PointField→+*R) (g : R) :
    archiveRawNormalizedR g (559:R) 0 3=eval rawCenter0FourthResidue g := by
  rw [rawCenter0FourthResidue,eval_small_coeffs f,Packing.data_eval]
  exact actual_center_zero_compact_fourth g

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
