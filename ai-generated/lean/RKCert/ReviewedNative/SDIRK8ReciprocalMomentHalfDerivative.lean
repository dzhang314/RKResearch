module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfPoly
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section

/-! The linear root of the half cubic has nonzero derivative in
every characteristic-1031 residue-field extension. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

noncomputable def halfCubic (R : Type*) [CommRing R] : R[X] :=
  (2*X-1)*((56*X-28)^2+3)

theorem halfCubic_derivative_at_half (w : R) (half : 2*w=1) :
    (halfCubic R).derivative.eval w=6 := by
  have z1 : 2*w-1=0:=sub_eq_zero.mpr half
  have z2 : 56*w-28=0:=by linear_combination 28*half
  norm_num [halfCubic,derivative_mul,derivative_sub,derivative_sq,z1,z2]

theorem half_poly_derivative_live [IsDomain S] (f : R→+*S) (x a b c d : R) (h : Head4 R)
    (hx : f x=0) (hh : h.map f=Head4.e0) (hc : f c=-6) (hd : f d=6)
    (na : f a≠0) (hp : (1031:S)=0) (w : S) (half : 2*w=1) :
    ((halfPoly x a b c d h).map f).derivative.eval w≠0 := by
  have fac : C (4213820620800000:S)*(halfPoly x a b c d h).map f=
      C (-(40320:S)^12*(f a)^3)*halfCubic S:=by
    simpa only [map_ofNat,map_neg,map_mul,map_pow,halfCubic,mul_assoc] using
      halfPoly_reduced f x a b c d h hx hh hc hd
  have nd : -(40320:S)^12*(f a)^3≠0:=
    mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (residue_mass_ne hp))) (pow_ne_zero _ na)
  have live : (halfCubic S).derivative.eval w≠0:=by
    rw [halfCubic_derivative_at_half w half]
    have e : (6:S)*172=1+1031:=by norm_num
    intro z
    rw [z,zero_mul,hp,add_zero] at e
    exact zero_ne_one e
  exact derivative_ne_of_scaled_factor _ _ _ _ w fac nd live

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
