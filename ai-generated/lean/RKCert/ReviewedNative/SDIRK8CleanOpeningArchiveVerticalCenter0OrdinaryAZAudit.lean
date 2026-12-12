module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0OrdinaryAZExpr

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
open NormalizedTable VerticalCenter2Suffix VerticalCenter0Record
open IntegerPolyRootReplay

variable {S : Type*} [CommRing S]

theorem actual_center_zero_ordinary_A_expr (f : PointField→+*S) (g : S)
    (root : eval monicComplement g=0) (i : Fin 3) :
    let p:=archiveRawReducedDeck g (559:S) 0
    let d:=-g*verticalRest (0:Fin 3) (0:S)*archiveRawNormalizedR g (559:S) 0 2
    ordinaryA 0 g 0 (archiveCleanForwardNumerator (559:S)) p d i=Packing.read g (centerZeroAExpr i) :=
  (actual_center_zero_ordinary_AZ_exprs f g root i).1

theorem actual_center_zero_ordinary_Z_expr (f : PointField→+*S) (g : S)
    (root : eval monicComplement g=0) (i : Fin 3) :
    let p:=archiveRawReducedDeck g (559:S) 0
    let d:=-g*verticalRest (0:Fin 3) (0:S)*archiveRawNormalizedR g (559:S) 0 2
    ordinaryZ 0 g 0 p d i=Packing.read g (centerZeroZExpr i) :=
  (actual_center_zero_ordinary_AZ_exprs f g root i).2

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse

#print axioms RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse.actual_center_zero_ordinary_A_expr
#print axioms RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse.actual_center_zero_ordinary_Z_expr
