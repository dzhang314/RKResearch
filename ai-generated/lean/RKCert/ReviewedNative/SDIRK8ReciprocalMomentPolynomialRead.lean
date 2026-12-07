module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentPolynomialJet

@[expose] public section

/-! Regard the finite moment Segre read as a polynomial in a chosen
chart parameter by using the very same ring-generic operations in
R[X]. Evaluation and residue maps are theorem-level naturality. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

noncomputable def chartPoly (x a b : R) (h rh rz : Head4 R[X]) : R[X] :=
  segre (cofactors (chartCols (C x) (C a) (C b) h rh rz))

theorem chartPoly_eval (x a b w : R) (h rh rz : Head4 R[X]) :
    (chartPoly x a b h rh rz).eval w=
      segre (cofactors (chartCols x a b (h.map (evalRingHom w))
        (rh.map (evalRingHom w)) (rz.map (evalRingHom w)))) := by
  simpa [chartPoly] using map_chart_segre (evalRingHom w) (C x) (C a) (C b) h rh rz

theorem chartPoly_map (f : R→+*S) (x a b : R) (h rh rz : Head4 R[X]) :
    (chartPoly x a b h rh rz).map f=
      chartPoly (f x) (f a) (f b) (h.map (mapRingHom f)) (rh.map (mapRingHom f))
        (rz.map (mapRingHom f)) := by
  simpa [chartPoly] using map_chart_segre (mapRingHom f) (C x) (C a) (C b) h rh rz

theorem constant_head_eval (h : Head4 R) (w : R) :
    (h.map C).map (evalRingHom w)=h := by
  apply Head4.eq_fields
  all_goals simp [Head4.map]

theorem constant_head_map (f : R→+*S) (h : Head4 R) :
    (h.map C).map (mapRingHom f)=(h.map f).map C := by
  apply Head4.eq_fields
  all_goals simp [Head4.map]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
