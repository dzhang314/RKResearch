module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0SparseCofactors
public import RKCert.ReviewedNative.IntegerPackedExprEquality

@[expose] public section

/-! A single actual normalized scalar at V=0. The packed check
is an integral identity with its own signed bound, not merely
agreement at the generator's sample points. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
open SmallProjectiveCubicCut ArchiveQ0.ExteriorPencil.NormalizedColumns ArchiveIntegerWedge
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def column2aData : ZP := [285184,-11984896,203865088,-1775886336,8356454400,-20182794240,20194836480]

private def column2aExpr : Expr :=
  (columnExpr (559:ℤ) (0:ℤ) none (some (2,3)) (2:Fin 4)).a

private theorem column2a_checked :
    equalCheck (2^56) column2aExpr (.atom column2aData)=true := by decide

theorem actual_center_zero_column_two_a {R : Type*} [CommRing R] (g : R) :
    (normalized g (559:R) (0:R) 2).a=eval column2aData g := by
  have h : readColumn g (columnExpr 559 0 none (some (2,3)) (2:Fin 4))=
      normalized g (559:R) (0:R) 2 := by
    simpa only [Int.cast_ofNat,Int.cast_zero] using
      read_column_expr g 559 0 none (some (2,3)) trivial
        (by simpa only [Int.cast_zero] using W_zero_supported g) (2:Fin 4)
  have p : (normalized g (559:R) (0:R) 2).a=Packing.read g column2aExpr :=
    (congrArg Segre.Col.a h).symm
  exact p.trans (eq_of_packed g column2a_checked)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
