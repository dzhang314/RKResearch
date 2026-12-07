module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfScalarEquations
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfJetAlgebra
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Apply the same half scalar equations in any square-zero jet
quotient. The needed approximation of V follows from x(W−1/2)=0,
so neither of the unknown physical clocks is used. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {R S : Type*} [CommRing R] [CommRing S]

theorem half_scalar_jet_transport (f : R→+*S)
    (x v w c d half : R) (h : Head4 R) (e : HalfScalarEquations x v w c d h)
    (hhalf : 2*half=1) (unit2 : IsUnit (2:R))
    (unitc : IsUnit (v*(v-1))) (unitd : IsUnit (v^2))
    (nil : (f x)^2=0) (wrel : f x*(f w-f half)=0) :
    h.map f=e0 ∧ f c= -6+f x ∧ f d=6-10*f x ∧
      f c*f (half-3*half^2*x)= -3+5*f x := by
  have E:=e.map f
  have hrel : 2*f half=1:=by
    simpa only [map_mul,map_ofNat,map_one] using congrArg f hhalf
  have u2 : IsUnit (2:S):=by simpa only [map_ofNat] using unit2.map f
  have uc : IsUnit (f v*(f v-1)):=by
    simpa only [map_mul,map_sub,map_one] using unitc.map f
  have ud : IsUnit ((f v)^2):=by simpa only [map_pow] using unitd.map f
  have vrel : 4*f v=2+f x:=by
    linear_combination 2*E.coord+2*wrel+f x*hrel
  obtain ⟨cc,dd⟩:=half_coeffs_first_jet (f x) (f v) (f c) (f d)
    nil vrel u2 uc ud E.cden E.dden
  refine ⟨E.base_zero nil u2,cc,dd,?_⟩
  rw [map_sub,map_mul,map_mul,map_pow,map_ofNat,cc]
  exact half_candidate_alternate_jet (f x) (f half) nil hrel

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
