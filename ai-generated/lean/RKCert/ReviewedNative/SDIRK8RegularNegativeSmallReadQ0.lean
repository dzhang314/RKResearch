module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallGateQ0

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337

theorem smallReadQ0 {R : Type*} [Field R] (u g : R)
    (h : RootCondition regularNegMods u g) :
    Kronecker.value u g graphQ0=evaluate u g resQ0 := by
  have e := read_packed_product h small_checked_Q0
  have one : evaluate u g [[1]]=1 := by
    simp only [evaluate,IntegerPolyRootReplay.eval,Int.cast_one,mul_zero,add_zero]
  have ch : ((17:ℤ):R)=0 := h.char
  rw [one,one_mul,modSourceQ0,modCoefficients_read u g traceColumnQ0 ch] at e
  rw [graphQ0,tensorCircuit_read,←eval_tensor_eq]
  exact e

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
