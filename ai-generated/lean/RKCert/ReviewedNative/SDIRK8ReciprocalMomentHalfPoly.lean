module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentPolynomialRead
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfOneBorder

@[expose] public section

/-! The half chart is an unexpanded polynomial in its affine right
alternate. Its entire reduced polynomial, not only its value at
one root, is exactly the known cubic border. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Polynomial Head4

variable {R S : Type*} [CommRing R] [CommRing S]

noncomputable def halfPoly (x a b c d : R) (h : Head4 R) : R[X] :=
  chartPoly x a b (h.map C) ⟨0,0,C c*X,C d⟩ (h.shift.map C)

theorem halfPoly_eval (x a b c d w : R) (h : Head4 R) :
    (halfPoly x a b c d h).eval w=
      segre (cofactors (chartCols x a b h ⟨0,0,c*w,d⟩ h.shift)) := by
  unfold halfPoly
  rw [chartPoly_eval]
  simp only [constant_head_eval]
  have r : (⟨0,0,C c*X,C d⟩:Head4 R[X]).map (evalRingHom w)=⟨0,0,c*w,d⟩:=by
    apply Head4.eq_fields
    all_goals simp [Head4.map]
  rw [r]

theorem halfPoly_reduced (f : R→+*S) (x a b c d : R) (h : Head4 R)
    (hx : f x=0) (hh : h.map f=e0) (hc : f c=-6) (hd : f d=6) :
    (4213820620800000:S[X])*(halfPoly x a b c d h).map f=
      -(40320:S[X])^12*(C (f a))^3*(2*X-1)*((56*X-28)^2+3) := by
  have hhC : (h.map C).map (mapRingHom f)=(e0:Head4 S[X]):=by
    rw [constant_head_map,hh]
    all_goals simp [Head4.map,Head4.e0]
  have hs : h.shift.map f=e1:=by rw [Head4.map_shift,hh]; rfl
  have hsC : (h.shift.map C).map (mapRingHom f)=(e1:Head4 S[X]):=by
    rw [constant_head_map,hs]
    all_goals simp [Head4.map,Head4.e1]
  have rh : (⟨0,0,C c*X,C d⟩:Head4 R[X]).map (mapRingHom f)=⟨0,0,-6*X,6⟩:=by
    apply Head4.eq_fields
    all_goals simp [Head4.map,hc,hd,map_ofNat]
  unfold halfPoly
  rw [chartPoly_map,hx,hhC,rh,hsC]
  unfold chartPoly
  rw [map_zero,chartCols_at_zero]
  exact half_border_segre (C (f a)) (X:S[X])

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
