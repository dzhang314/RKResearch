module

public import RKCert.ReviewedNative.SDIRK8MiddleMomentMatrix

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.CentralPower
open ThreeCoordinateKernel QuadraticKernel
variable {K : Type*} [Field K]

def mrow0 (g : K) : Triple K := ⟨10080*g^2-10080*g+1680,5040*g^2-3360*g+420,3360*g^2-1680*g+168⟩
def mrow1 (g : K) : Triple K := ⟨5040*g^2-3360*g+420,1680*g^2-840*g+84,840*g^2-336*g+28⟩
def mrow2 (g : K) : Triple K := ⟨3360*g^2-1680*g+168,840*g^2-336*g+28,336*g^2-112*g+8⟩

def gramTwo (g x y : K) :=
  let u:=profile g x
  dot ⟨dot (mrow0 g) u,dot (mrow1 g) u,dot (mrow2 g) u⟩ (profile g y)

end RKResearch.Certified.Graded.DepthEight.CentralPower
