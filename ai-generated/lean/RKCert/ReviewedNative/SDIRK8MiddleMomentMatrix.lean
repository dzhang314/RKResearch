module

public import RKCert.ReviewedNative.SDIRK8QuadraticEndProfile

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.QuadraticKernel
open ThreeCoordinateKernel
variable {K : Type*} [Field K]

def row0 (g : K) : Triple K := ⟨-10080*g^3+15120*g^2-5040*g+420,-5040*g^3+5040*g^2-1260*g+84,-3360*g^3+2520*g^2-504*g+28⟩
def row1 (g : K) : Triple K := ⟨-5040*g^3+5040*g^2-1260*g+84,-1680*g^3+1260*g^2-252*g+14,-840*g^3+504*g^2-84*g+4⟩
def row2 (g : K) : Triple K := ⟨-3360*g^3+2520*g^2-504*g+28,-840*g^3+504*g^2-84*g+4,-336*g^3+168*g^2-24*g+1⟩

def signal (g : K) (p : Triple K) : Triple K :=
  ⟨dot (row0 g) p,dot (row1 g) p,dot (row2 g) p⟩

def rawCubic (g x y : K) := dot (signal g (profile g x)) (profile g y)

end RKResearch.Certified.Graded.DepthEight.QuadraticKernel
