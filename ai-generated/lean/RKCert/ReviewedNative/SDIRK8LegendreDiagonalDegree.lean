module

public import RKCert.ReviewedNative.SDIRK8LegendreDiagonalExpressions
public import RKCert.ReviewedNative.SDIRK8ValuationLegendreTensor

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Expressions
open IntegerPolyRootReplay.DiagonalGrid Tensor

/- The actual expression tree, not a degree inferred from input samples. -/
set_option maxRecDepth 4096 in
theorem physical_degree : degree left=22 := by decide

set_option maxRecDepth 4096 in
theorem target_degree : degree (right coefficients)=22 := by decide

end RKResearch.Certified.Graded.DepthNine.Legendre.Expressions
