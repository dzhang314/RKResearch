module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1SparseRear

@[expose] public section

/-! The actual center-one column-three a-coordinate is one signed
six-term exterior read. Its right slot is fixed to (1,2), and the
only matrix is the affine hop word. This module supplies no data. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open SmallProjectiveCubicCut ArchiveQ0.ExteriorPencil.NormalizedColumns ArchiveIntegerWedge
open IntegerPolyRootReplay.Packing

def centerOneC3AExpr (u : ℤ) : Expr :=
  sumUpper (fun i j=>
    .times (headExpr true u i j)
      (.times (wedgeExpr (wordExpr 1) i j 1 2) (headExpr true 1 1 2)))

/-- The sign is the literal positive column-three branch of the
stock reader. In particular no negated column-two is substituted. -/
theorem center_one_c3_a_expr (u : ℤ) :
    (centerOneColumnExpr u (3:Fin 4)).a=centerOneC3AExpr u := rfl

theorem actual_center_one_c3_a_read {R : Type*} [CommRing R] (g : R) (u : ℤ) :
    (normalized g (u:R) (1:R) (3:Fin 4)).a=
      IntegerPolyRootReplay.Packing.read g (centerOneC3AExpr u) := by
  rw [←center_one_c3_a_expr]
  exact (congrArg Segre.Col.a (actual_center_one_column_expr g u (3:Fin 4))).symm

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
