module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeColumnCertificateS

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337

theorem columnReadS {R : Type*} [Field R] (u g : R)
    (h : RootCondition regularNegMods u g) :
    Kronecker.value u g graphS=evaluate u g resS := by
  have e := read_ideal_by_columns h (a:=[[1]]) (b:=modSourceS) (c:=resS)
    (w:=witS) (base:=2^32) (n:=20)
    (by decide) (by decide) (by decide) (by decide) (by decide) regular_S_columns
  have one : evaluate u g [[1]]=1 := by
    simp only [evaluate,IntegerPolyRootReplay.eval,Int.cast_one,mul_zero,add_zero]
  have ch : ((17:ℤ):R)=0 := h.char
  rw [one,one_mul,modSourceS,modCoefficients_read u g traceColumnS ch] at e
  rw [graphS,tensorCircuit_read,←eval_tensor_eq]
  exact e

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
