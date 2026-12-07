module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentPolynomialRead
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentChartBasis
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfOneBorder
import Mathlib.Tactic.Ring

@[expose] public section

/-! The one-center root polynomial keeps the actual integral t
constant and uses q=w²t. At reciprocal zero it specializes exactly
to the small cubic, proved as a polynomial equality. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Polynomial Head4

variable {R S : Type*} [CommRing R] [CommRing S]

noncomputable def onePoly (x a b t : R) : R[X] :=
  chartPoly x a b (oneHead X (X^2*C t)) (oneRhat (X^2*C t))
    (oneRz X (X^2*C t) (C t))

theorem onePoly_eval (x a b t w : R) :
    (onePoly x a b t).eval w=
      segre (cofactors (chartCols x a b (oneHead w (w^2*t)) (oneRhat (w^2*t))
        (oneRz w (w^2*t) t))) := by
  unfold onePoly
  rw [chartPoly_eval]
  have h : (oneHead (X:R[X]) (X^2*C t)).map (evalRingHom w)=oneHead w (w^2*t):=by
    apply Head4.eq_fields
    all_goals simp [Head4.map,oneHead] <;> ring
  have r : (oneRhat ((X:R[X])^2*C t)).map (evalRingHom w)=oneRhat (w^2*t):=by
    apply Head4.eq_fields
    all_goals simp [Head4.map,oneRhat] <;> ring
  have z : (oneRz (X:R[X]) (X^2*C t) (C t)).map (evalRingHom w)=oneRz w (w^2*t) t:=by
    apply Head4.eq_fields
    all_goals simp [Head4.map,oneRz] <;> ring
  rw [h,r,z]

theorem onePoly_reduced (f : R→+*S) (x a b t : R) (hx : f x=0) (ht : f t=0) :
    (2880:S[X])^6*(onePoly x a b t).map f=
      (16:S[X])^2*120*(40320:S[X])^12*(C (f a))^3*(2*X+1)*((8*X+4)^2-5) := by
  have h : (oneHead (X:R[X]) (X^2*C t)).map (mapRingHom f)=⟨X,1,0,0⟩:=by
    apply Head4.eq_fields
    all_goals simp [Head4.map,oneHead,ht]
  have r : (oneRhat ((X:R[X])^2*C t)).map (mapRingHom f)=(e2:Head4 S[X]):=by
    apply Head4.eq_fields
    all_goals simp [Head4.map,oneRhat,Head4.e2,ht]
  have z : (oneRz (X:R[X]) (X^2*C t) (C t)).map (mapRingHom f)=⟨-1,0,0,0⟩:=by
    apply Head4.eq_fields
    all_goals simp [Head4.map,oneRz,ht]
  unfold onePoly
  rw [chartPoly_map,hx,h,r,z]
  unfold chartPoly
  rw [map_zero,chartCols_at_zero]
  exact one_border_segre (C (f a)) (X:S[X])

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
