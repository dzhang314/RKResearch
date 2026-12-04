module

public import RKCert.ReviewedNative.SDIRK8LegendreDiagonalInterface

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Packed
open IntegerPolyRootReplay IntegerPolyRootReplay.DiagonalGrid IntegerPolyRootReplay.Kronecker
open Expressions Tensor

def base : ℕ:=2^128*2^128
def lhs22:=slice 22 left
def rhs22:=slice 22 (right coefficients)

/- Degrees in the first encoded ratio, not the diagonal degree used for the outer grid. -/
set_option maxRecDepth 4096 in
theorem strides22 : max (xDegree lhs22) (xDegree rhs22)<59 := by decide

set_option maxRecDepth 4096 in
theorem magnitude22 : magnitude lhs22+magnitude rhs22<base := by decide

end RKResearch.Certified.Graded.DepthNine.Legendre.Packed
