module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfPoly
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfLinearJet

@[expose] public section

/-! The candidate's normalized head reductions are the only data
needed to transport its first-order cofactor and Segre identities
through any ring homomorphism. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {R S : Type*} [CommRing R] [CommRing S]

theorem half_candidate_cofs_map (f : R→+*S) (x a b c d w : R) (h : Head4 R)
    (hh : h.map f=e0) (hc : f c*f w= -3+5*f x) (hd : f d=6-10*f x) :
    (cofactors (chartCols x a b h ⟨0,0,c*w,d⟩ h.shift)).map f=
      cofactors (halfLinearCols (f x) (f a) (f b)) := by
  have sh : h.shift.map f=e1:=by rw [Head4.map_shift,hh]; rfl
  have rh : (⟨0,0,c*w,d⟩:Head4 R).map f=⟨0,0,-3+5*f x,6-10*f x⟩:=by
    apply Head4.eq_fields
    all_goals simp [Head4.map,hc,hd]
  unfold halfLinearCols
  rw [map_cofactors,map_chartCols,hh,rh,sh]

theorem half_poly_candidate_vanish (f : R→+*S) (x a b c d w : R) (h : Head4 R)
    (hh : h.map f=e0) (hc : f c*f w= -3+5*f x) (hd : f d=6-10*f x)
    (nil : (f x)^2=0) (unit : IsUnit (20:S)) :
    f ((halfPoly x a b c d h).eval w)=0 := by
  rw [halfPoly_eval,map_segre,half_candidate_cofs_map f x a b c d w h hh hc hd]
  exact (half_linear_candidate_cofactors (f x) (f a) (f b) nil unit).2.2.2

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
