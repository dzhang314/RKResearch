module

public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorColumns
public import RKCert.ReviewedNative.BivariateSparsePackedColumns

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay NativePencilProjection

def regularSparseColumnCheck (n : ℕ) : Bool :=
  Packing.equalCheck (2^576)
    (sparseSumProductColumn regularCofactorA regularCofactorB evenColumns discriminantColumns n)
    (.atom (if n=0 then regularRawR else []))

theorem regular_sparse_same (n : ℕ) :
    regularSparseColumnCheck n=regularColumnCheck n :=
  sparse_sum_product_check regularCofactorA regularCofactorB evenColumns discriminantColumns n
    (2^576) (.atom (if n=0 then regularRawR else []))

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
