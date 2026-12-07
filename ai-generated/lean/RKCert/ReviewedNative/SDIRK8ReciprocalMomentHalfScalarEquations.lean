module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHeadAlgebra
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentNaturality
public import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Data.Nat.Cast.Basic

@[expose] public section

/-! The small exact half-chart scalar equations, retained independently
of any valuation or field inverse. Every equation maps to a quotient
ring and the normalized base becomes e0 whenever x² vanishes. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {R S : Type*} [CommRing R] [CommRing S]

structure HalfScalarEquations (x v w c d : R) (h : Head4 R) : Prop where
  coord : 2*v-1=x*w
  cden : c*(v*(v-1))=2-v
  dden : d*v^2=2*(v-1)*(v-2)
  h0 : h.h0=1
  h1 : h.h1=x^2*(c*w)
  h2 : 2*h.h2=x^2*d
  h3 : h.h3=0

theorem HalfScalarEquations.map (f : R→+*S) {x v w c d : R} {h : Head4 R}
    (e : HalfScalarEquations x v w c d h) :
    HalfScalarEquations (f x) (f v) (f w) (f c) (f d) (h.map f) := by
  constructor
  · simpa only [map_sub,map_mul,map_one,map_ofNat] using congrArg f e.coord
  · simpa only [map_mul,map_sub,map_one,map_ofNat] using congrArg f e.cden
  · simpa only [map_mul,map_pow,map_sub,map_one,map_ofNat] using congrArg f e.dden
  · simpa only [Head4.map,map_one] using congrArg f e.h0
  · simpa only [Head4.map,map_mul,map_pow] using congrArg f e.h1
  · simpa only [Head4.map,map_mul,map_pow,map_ofNat] using congrArg f e.h2
  · simpa only [Head4.map,map_zero] using congrArg f e.h3

theorem HalfScalarEquations.base_zero {x v w c d : R} {h : Head4 R}
    (e : HalfScalarEquations x v w c d h) (nil : x^2=0) (unit : IsUnit (2:R)) : h=e0 := by
  apply Head4.eq_fields
  · exact e.h0
  · simpa only [Head4.e0,nil,zero_mul] using e.h1
  · apply unit.mul_right_inj.mp
    simpa only [Head4.e0,nil,zero_mul,mul_zero] using e.h2
  · exact e.h3

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
