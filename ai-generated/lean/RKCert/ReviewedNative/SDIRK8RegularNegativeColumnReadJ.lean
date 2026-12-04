module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeColumnCertificateJ

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337

theorem columnReadJ {R : Type*} [Field R] (u g : R)
    (h : RootCondition regularNegMods u g) :
    Kronecker.value u g graphJ=evaluate u g resJ := by
  have e := read_ideal_by_columns h (a:=[[1]]) (b:=modSourceJ) (c:=resJ)
    (w:=witJ) (base:=2^32) (n:=20)
    (by decide) (by decide) (by decide) (by decide) (by decide) regular_J_columns
  have one : evaluate u g [[1]]=1 := by
    simp only [evaluate,IntegerPolyRootReplay.eval,Int.cast_one,mul_zero,add_zero]
  have ch : ((17:ℤ):R)=0 := h.char
  rw [one,one_mul,modSourceJ,modCoefficients_read u g traceColumnJ ch] at e
  rw [graphJ,tensorCircuit_read,←eval_tensor_eq]
  exact e

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
