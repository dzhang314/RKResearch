module

public import RKCert.ReviewedNative.IntegerPolyRootReplay

@[expose] public section

/-! Literal monic center-zero complement from the exact arithmetic
record. No tensor relation, minor fit, or inverse is asserted here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Record
open IntegerPolyRootReplay

def complementBlocks : List ZP := [
  [801,923,339,907,788,450],
  [9,892,23,421,144,784],
  [735,72,168,762,5,754],
  [988,656,283,764,296,69],
  [441,601,103,1]]

def monicComplement : ZP := complementBlocks.flatten

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Record
