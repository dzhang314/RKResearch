module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentPolynomialRead
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentChartBasis
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroBorder

@[expose] public section

/-! The zero-center polynomial holds the actual two coefficient
ratios and J fixed while varying W. The reduction pays the exact
degree-twelve product with the correct doubled right alternate. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Polynomial Head4

variable {R S : Type*} [CommRing R] [CommRing S]

noncomputable def zeroPoly (x a b ct cq j : R) : R[X] :=
  chartPoly x a b (zeroHead (C ct*X^2) (C cq*X)) (zeroRhat (C cq*X))
    (zeroRz (C x) (C j))

theorem zeroPoly_eval (x a b ct cq j w : R) :
    (zeroPoly x a b ct cq j).eval w=
      segre (cofactors (chartCols x a b (zeroHead (ct*w^2) (cq*w))
        (zeroRhat (cq*w)) (zeroRz x j))) := by
  unfold zeroPoly
  rw [chartPoly_eval]
  have h : (zeroHead (C ct*(X:R[X])^2) (C cq*X)).map (evalRingHom w)=
      zeroHead (ct*w^2) (cq*w):=by
    apply Head4.eq_fields
    all_goals simp [Head4.map,zeroHead]
  have r : (zeroRhat (C cq*(X:R[X]))).map (evalRingHom w)=zeroRhat (cq*w):=by
    apply Head4.eq_fields
    all_goals simp [Head4.map,zeroRhat]
  have z : (zeroRz (C x) (C j)).map (evalRingHom w)=zeroRz x j:=by
    apply Head4.eq_fields
    all_goals simp [Head4.map,zeroRz]
  rw [h,r,z]

theorem zeroPoly_reduced (f : R→+*S) (x a b ct cq j : R)
    (hx : f x=0) (hct : 2*f ct=1) (hcq : f cq=1) :
    (2:S[X])^6*(zeroPoly x a b ct cq j).map f=
      (10752:S[X])^6*(C (f a))^3*995742720000*(3*(X*(X+1))+1)*(5*(X*(X+1))+1)*
        ZeroGuards.genericG (X*(X+1)) := by
  have h : (zeroHead (C ct*(X:R[X])^2) (C cq*X)).map (mapRingHom f)=
      ⟨C (f ct)*X^2,X,1,0⟩:=by
    apply Head4.eq_fields
    all_goals simp [Head4.map,zeroHead,hcq]
  have r : (zeroRhat (C cq*(X:R[X]))).map (mapRingHom f)=⟨0,0,X,2⟩:=by
    apply Head4.eq_fields
    all_goals simp [Head4.map,zeroRhat,hcq]
  have z : (zeroRz (C x) (C j)).map (mapRingHom f)=⟨-1,0,0,0⟩:=by
    apply Head4.eq_fields
    all_goals simp [Head4.map,zeroRz,hx]
  have e:=congrArg (C:S→+*S[X]) hct
  simp only [map_mul,map_ofNat,map_one] at e
  have rel : (2:S[X])*(C (f ct)*X^2)=X^2:=by
    rw [←mul_assoc,e,one_mul]
  unfold zeroPoly
  rw [chartPoly_map,hx,h,r,z]
  unfold chartPoly
  rw [map_zero,chartCols_at_zero]
  exact zero_border_segre (C (f a)) (C (f ct)*X^2) (X:S[X]) rel

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
