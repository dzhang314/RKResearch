module

public import RKCert.ReviewedNative.SDIRK8ValuationClockTensor

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.SymmetricSource
open IntegerPolyRootReplay.Kronecker KroneckerSource

def base : ℕ := 2^224*2^224
def left36 := integralC 36
def right36 := scaledC 36 coefficients

theorem degrees36 : xDegree left36=68 ∧ xDegree right36=54 := by decide

theorem magnitude36 : 2^218*2^219 ≤ magnitude left36+magnitude right36 ∧
    magnitude left36+magnitude right36 < 2^219*2^219 := by decide

end RKResearch.Certified.Graded.DepthNine.RegularClock.SymmetricSource
