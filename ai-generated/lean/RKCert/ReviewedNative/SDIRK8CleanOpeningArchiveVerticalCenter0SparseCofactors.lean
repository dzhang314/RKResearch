module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveSparseIntegerWedgeRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0SparseRear

@[expose] public section

/-! Specialize the signed sparse reader to the three center-zero
cofactors needed for the original ordinary incidence determinant.
This is a structural read, before any prime or modulus reduction. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
open SmallProjectiveCubicCut GradedPathHeight.MiddlePencil
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns ArchiveIntegerWedge
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {R : Type*} [CommRing R]

theorem W_zero_supported (g : R) : HasUpperSupport (W g (0:R)) (some (2,3)) := by
  rw [W_center_zero]
  intro m
  simp [ArchiveQ0.ExteriorPencil.contract,e23,view,ArchiveQ0.wedge,scaleKernel]

def rawCenter0Expr (u : ℤ) (i : Fin 3) : Expr :=
  firstThreeExpr u 0 none (some (2,3)) i

theorem actual_raw_center0_read (g : R) (u : ℤ) (i : Fin 3) :
    archiveRawNormalizedR g (u:R) 0 i.castSucc=Packing.read g (rawCenter0Expr u i) := by
  simpa only [rawCenter0Expr,Int.cast_zero] using
    (read_first_three g u 0 none (some (2,3)) trivial
      (by simpa only [Int.cast_zero] using W_zero_supported g) i).symm

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
