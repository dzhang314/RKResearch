module

public import RKCert.ReviewedNative.SDIRK8CentralSecantModel2
public import RKCert.ReviewedNative.SDIRK8CentralSecantSecReduction

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.CentralSecant
open ThreeCoordinateKernel AffineCubicSecants CentralPower IntegerPolyRootReplay IntegerPolyRootReplay.Packing LostHead
def secTwo0 : ZP := [-12,1316,-62720,1722672,-30430176,364721280,-3043837440,17826278400,-72674542080,200733603840,-354132172800,349119590400,-121927680000,-45519667200,22759833600]
def secTwo1 : ZP := [6,-588,23464,-473760,4253760,17082240,-946471680,12490813440,-95456390400,476567884800,-1599894374400,3583860940800,-5161198694400,4438167552000,-1991485440000,341397504000]
def secTwo2 : ZP := [-3,154,4116,-545328,20194608,-420194880,5665887360,-52455997440,342414414720,-1591186705920,5251188096000,-12142777651200,19179833702400,-19903474483200,12819476275200,-4608866304000,682795008000]

variable {K : Type*} [Field K]

def secTwo (g : K) : Triple K := ⟨eval secTwo0 g,eval secTwo1 g,eval secTwo2 g⟩

end RKResearch.Certified.Graded.DepthEight.CentralSecant
