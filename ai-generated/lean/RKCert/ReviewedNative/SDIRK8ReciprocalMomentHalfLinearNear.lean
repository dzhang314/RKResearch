module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfLinearJet
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentJetCongruence

@[expose] public section

/-! Transfer the nilpotent candidate's cofactor equations to exact
membership modulo x², using the common principal-power quotient. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open PrincipalPower Head4

variable {R S : Type*} [CommRing R] [CommRing S]

theorem halfLinearCols_map (f : R→+*S) (x a b : R) :
    (halfLinearCols x a b).map f=halfLinearCols (f x) (f a) (f b) := by
  unfold halfLinearCols
  rw [map_chartCols]
  have e : (e0:Head4 R).map f=e0:=by
    apply Head4.eq_fields
    all_goals simp [Head4.map,Head4.e0]
  have s : (e1:Head4 R).map f=e1:=by
    apply Head4.eq_fields
    all_goals simp [Head4.map,Head4.e1]
  have r : (⟨0,0,-3+5*x,6-10*x⟩:Head4 R).map f=⟨0,0,-3+5*f x,6-10*f x⟩:=by
    apply Head4.eq_fields
    all_goals simp [Head4.map,map_ofNat]
  rw [e,r,s]

theorem half_linear_candidate_near (x a b : R) (unit : IsUnit (20:R)) :
    let q:=cofactors (halfLinearCols x a b)
    Near x 2 q.k0 (-x*q.k1) ∧ Near x 2 (20*q.k2) (-12*x*q.k1) ∧
      Near x 2 (20*q.k3) ((12-21*x)*q.k1) ∧ x^2∣segre q := by
  let f:=jetMap x 2
  let q:=cofactors (halfLinearCols x a b)
  have u : IsUnit (20:JetRing x 2):=by
    simpa only [map_ofNat] using unit.map f
  have qm : q.map f=cofactors (halfLinearCols (f x) (f a) (f b)):=by
    unfold q
    rw [map_cofactors,halfLinearCols_map]
  have e:=half_linear_candidate_cofactors (f x) (f a) (f b) (jet_power_zero x 2) u
  dsimp only at e
  rw [←qm] at e
  refine ⟨?_,?_,?_,?_⟩
  · apply (near_iff_jet x 2 _ _).2
    simpa only [FourScalars.map,map_neg,map_mul] using e.1
  · apply (near_iff_jet x 2 _ _).2
    simpa only [FourScalars.map,map_neg,map_mul,map_ofNat] using e.2.1
  · apply (near_iff_jet x 2 _ _).2
    simpa only [FourScalars.map,map_sub,map_mul,map_ofNat] using e.2.2.1
  · have h : Near x 2 (segre q) 0:=by
      apply (near_iff_jet x 2 _ _).2
      change f (segre q)=f 0
      rw [map_segre,map_zero]
      exact e.2.2.2
    simpa only [Near,sub_zero] using h

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
