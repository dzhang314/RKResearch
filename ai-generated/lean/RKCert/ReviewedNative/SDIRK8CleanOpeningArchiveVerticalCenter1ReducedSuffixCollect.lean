module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1ZProdSuffix
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1CrossSuffix
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1XProdSuffix

@[expose] public section

/-! Join the three separately checked center-one suffix remainders,
without recomputing any product, carry, or row. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open NormalizedTable IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open VerticalCenter1Record (monicComplement)

def centerOneReducedSuffixExprs : Fin 3→Expr :=
  ![.atom centerOneSuffixS0Residue,.atom centerOneSuffixS1Residue,.atom centerOneSuffixS2Residue]

theorem actual_center_one_reduced_suffix_reads {R : Type*} [CommRing R]
    (f : PointField→+*R) (g : R) (root : eval monicComplement g=0) :
    CenterOneSuffixReads g (archiveRawReducedDeck g (559:R) (1:R)) centerOneReducedSuffixExprs :=
  ⟨actual_center_one_z_product_suffix_residue f g root,
    actual_center_one_cross_suffix_residue f g root,
    actual_center_one_x_suffix_residue f g root⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
