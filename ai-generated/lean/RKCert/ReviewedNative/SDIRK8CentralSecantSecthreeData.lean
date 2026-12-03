module

public import RKCert.ReviewedNative.SDIRK8CentralSecantModel3
public import RKCert.ReviewedNative.SDIRK8CentralSecantSecReduction

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.CentralSecant
open ThreeCoordinateKernel AffineCubicSecants CentralPower IntegerPolyRootReplay IntegerPolyRootReplay.Packing LostHead
def secThree0 : ZP := [4,-224,5096,-61152,416640,-1606080,3185280,-2257920,-1128960]
def secThree1 : ZP := [-2,84,-924,-7056,252000,-2439360,11833920,-30481920,38949120,-16934400]
def secThree2 : ZP := [1,14,-2814,81144,-1108800,8507520,-38515680,102170880,-151562880,110073600,-33868800]

variable {K : Type*} [Field K]

def secThree (g : K) : Triple K := ⟨eval secThree0 g,eval secThree1 g,eval secThree2 g⟩

end RKResearch.Certified.Graded.DepthEight.CentralSecant
