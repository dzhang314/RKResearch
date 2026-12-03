module

public import RKCert.ReviewedNative.SDIRK8NineNodalSpacing
public import RKCert.ReviewedNative.SDIRK8ShortFaceCombination

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.OrdinaryNodal
open DepthEight.LostHead DepthEight.ShortFace
variable {K : Type*} [CommRing K]

def valQ (g y : K) (v : Seq) := hor3 y (values g v)
def valWide (g y : K) (v : Seq) := hor10 y (values g v)

end RKResearch.Certified.Graded.DepthNine.OrdinaryNodal
