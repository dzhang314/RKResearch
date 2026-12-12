module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1PaidOrdinaryRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1OmittedThreeExpr

@[expose] public section

/-! Final signed weighted assembly from the three supplied ordinary
A times doubled-Z-pair reads. The stock factor 4 is retained. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open NormalizedTable IntegerPolyRootReplay IntegerPolyRootReplay.Packing

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times

def centerOnePaidMinorAssembly (T : Fin 3→Expr) : Expr :=
  let P:=centerOnePaidOrdinaryPairs
  .coeff ((2238:ℤ)^2) (centerOneMiddleX ⊠
    ((T 0 ⊠ centerOneOmittedWedgeExpr P 1 2) ⊟
      (T 1 ⊠ centerOneOmittedWedgeExpr P 0 2) ⊞ T 2 ⊠ centerOneOmittedWedgeExpr P 0 1))

theorem actual_center_one_paid_minor_assembly {R : Type*} [CommRing R]
    (f : PointField→+*R) (g : R) (A D T : Fin 3→Expr)
    (fitA : CenterOneOmittedAFits g A) (fitD : CenterOneOmittedDoubleZFits g D)
    (t0 : Packing.read g (A 0)*Packing.read g (D 1)*Packing.read g (D 2)=Packing.read g (T 0))
    (t1 : Packing.read g (A 1)*Packing.read g (D 0)*Packing.read g (D 2)=Packing.read g (T 1))
    (t2 : Packing.read g (A 2)*Packing.read g (D 0)*Packing.read g (D 1)=Packing.read g (T 2)) :
    4*archiveCenterMinor (1:Fin 3) g (559:R) (1:R) ((3:Fin 4).succAbove)=
      Packing.read g (centerOnePaidMinorAssembly T) := by
  calc
    _=Packing.read g (centerOneOmittedThreeExpr centerOnePaidOrdinaryPairs A D) :=
      actual_center_one_omitted_three_scaled_of_reads g centerOnePaidOrdinaryPairs
        (actual_center_one_paid_opening_pairs f g) A D fitA fitD
    _=_:=by simp only [centerOneOmittedThreeExpr,centerOnePaidMinorAssembly,Packing.read,t0,t1,t2]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
