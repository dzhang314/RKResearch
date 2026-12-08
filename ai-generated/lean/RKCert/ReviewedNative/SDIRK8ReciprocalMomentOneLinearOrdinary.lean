module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOneLinearClockDeck
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOneOrdinaryResidue
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOrdinaryHeadDiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section

/-! The linear one-center ordinary determinant uses the exact divided
head recurrence. Its three common row factors have fixed nonzero
residues. No inverse clock product or additional cofactor jet is used. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open PrincipalPower Head4

section Ring
variable {R : Type*} [CommRing R]

theorem one_linear_divided_factors_literal (h : Head4 R) (r : R)
    (h1 : h.eval 1= -3360) (r0 : r= -6720) :
    ordinaryHeadEDiv 0 1 [1119,921,2,1] h r= -3476521440 ∧
    ordinaryHeadEDiv 0 1 [560,921,2,1] h r= -1742905920 ∧
    ordinaryHeadEDiv 0 1 [560,1119,2,1] h r= -2116793280 := by
  norm_num [ordinaryHeadEDiv,ordinaryMarkDiv,ordinaryMarkFlow_zero,h1,r0]

end Ring

private theorem value_live {R : Type*} [Field R] (hp : (1031:R)=0)
    (n k q : R) (e : n*k=1+1031*q) : n≠0 := by
  intro z
  rw [z,zero_mul,hp,zero_mul,add_zero] at e
  exact zero_ne_one e

theorem one_linear_divided_deck_ne {R : Type*} [Field R] (u : R) (d : Fin 6→R)
    (h : Head4 R) (r : R) (hp : (1031:R)=0) (orientation : u=559)
    (first : d 0=1+u) (second : d 1=1+2*u)
    (third : d 2=921) (fourth : d 3=2) (fifth : d 4=1) (last : d 5=1)
    (h1 : h.eval 1= -3360) (r0 : r= -6720) :
    ordinaryHeadMinorDiv 0 u 1 d h r≠0 := by
  let C:=fun i : Fin 3=>ordinaryHeadEDiv 0 1 (ordinaryInterior d i) h r
  have d0 : d 0=560:=by rw [first,orientation];norm_num
  have d1 : d 1=1119:=by rw [second,orientation];norm_num
  obtain ⟨F0,F1,F2⟩:=one_linear_divided_factors_literal h r h1 r0
  have c0 : C 0= -3476521440:=by
    change ordinaryHeadEDiv 0 1 [d 1,d 2,d 3,d 4] h r=_
    rw [d1,third,fourth,fifth]
    exact F0
  have c1 : C 1= -1742905920:=by
    change ordinaryHeadEDiv 0 1 [d 0,d 2,d 3,d 4] h r=_
    rw [d0,third,fourth,fifth]
    exact F1
  have c2 : C 2= -2116793280:=by
    change ordinaryHeadEDiv 0 1 [d 0,d 1,d 3,d 4] h r=_
    rw [d0,d1,fourth,fifth]
    exact F2
  have CLive (i : Fin 3) : C i≠0:=by
    fin_cases i
    · change C 0≠0
      rw [c0]
      exact value_live hp _ 532 (-1793898551) (by norm_num)
    · change C 1≠0
      rw [c1]
      exact value_live hp _ 27 (-45643511) (by norm_num)
    · change C 2≠0
      rw [c2]
      exact value_live hp _ 658 (-1350969911) (by norm_num)
  have dLive (i : Fin 3) : d (ordinarySite i)≠0:=by
    fin_cases i
    · change d 0≠0
      rw [d0]
      exact value_live hp _ 753 409 (by norm_num)
    · change d 1≠0
      rw [d1]
      exact value_live hp _ 949 1030 (by norm_num)
    · change d 2≠0
      rw [third]
      exact value_live hp _ 478 427 (by norm_num)
  let s:=fun i : Fin 3=>(12:R)*C i*d (ordinarySite i)*3
  have n12 : (12:R)≠0:=value_live hp _ 86 1 (by norm_num)
  have n3 : (3:R)≠0:=value_live hp _ 344 1 (by norm_num)
  have sLive (i : Fin 3) : s i≠0:=
    mul_ne_zero (mul_ne_zero (mul_ne_zero n12 (CLive i)) (dLive i)) n3
  have row (i : Fin 3) :
      ordinaryHeadRowDiv 0 u 1 d h r i=Vec3.scale (s i) (oneResidueRow u (d (ordinarySite i))) := by
    unfold ordinaryHeadRowDiv
    rw [last,ordinary_divided_head_at_last_one]
    change ordinaryMomentRow 0 u 1 (d (ordinarySite i)) (C i) (C i*(d (ordinarySite i)-1))=_
    simpa only [mul_one,show (2+1:R)=3 by norm_num] using
      one_ordinary_row_scale u (d (ordinarySite i)) 1 (C i)
  unfold ordinaryHeadMinorDiv
  rw [row 0,row 1,row 2,det3_scale_rows]
  change (s 0*s 1*s 2)*det3 (oneResidueRow u (d 0)) (oneResidueRow u (d 1))
    (oneResidueRow u (d 2))≠0
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (sLive 0) (sLive 1)) (sLive 2))
  rw [first,second]
  exact one_residue_det_ne u (d 2) hp orientation (Or.inr third)

variable {K : Type*} [Field K]

theorem one_linear_integral_head_divided (T : ValuationSubring K) (x W Q t C H J : T)
    (small : IsLocalRing.residue T x=0) (hH : 2*H=1) (hJ : 6*J=1)
    (near : Near x 2 W (-H-J*x)) (relation : Q=W^2*t) (tp : t=x^3*C)
    (linear : 2*IsLocalRing.residue T W+1=0) :
    ∃ r : T, (oneHead W Q).eval 0=x*r ∧ IsLocalRing.residue T r= -6720 ∧
      ((oneHead W Q).map (IsLocalRing.residue T)).eval 1= -3360 := by
  let ρ:=IsLocalRing.residue T
  have sx : ρ x=0:=small
  obtain ⟨s,hs⟩:=near
  change W-(-H-J*x)=x^2*s at hs
  let r:=-(40320:T)*J+40320*x*s+6720*x^2*W^2*C
  have h0 : (oneHead W Q).eval 0=x*r:=by
    norm_num [oneHead,Head4.eval,massMoment,r]
    rw [relation,tp]
    linear_combination 40320*hs-20160*hH
  have jρ : 6*ρ J=1:=by simpa only [map_mul,map_ofNat,map_one] using congrArg ρ hJ
  have r0 : ρ r= -6720:=by
    simp [r,sx,map_ofNat]
    linear_combination 6720*jρ
  have t0 : ρ t=0:=by simp [tp,sx]
  have q0 : ρ Q=0:=by simp [relation,t0]
  have hm : (oneHead W Q).map ρ=⟨ρ W,1,0,0⟩:=by
    apply Head4.eq_fields
    all_goals simp [oneHead,Head4.map,q0]
  refine ⟨r,h0,r0,?_⟩
  rw [hm]
  norm_num [Head4.eval,massMoment]
  linear_combination 10080*linear

variable [CharZero K]

theorem one_linear_ordinary_deck_impossible (T : ValuationSubring K)
    (x U V W Q t C H J : T) (d : Fin 6→T)
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (hp : (1031:IsLocalRing.ResidueField T)=0) (orientation : IsLocalRing.residue T U=559)
    (center : IsLocalRing.residue T V=1)
    (wval : (W:K)=oneW (x:K) (V:K)) (qval : (Q:K)=oneQ (x:K) (V:K))
    (relation : Q=W^2*t) (tp : t=x^3*C)
    (hH : 2*H=1) (hJ : 6*J=1) (near : Near x 2 W (-H-J*x))
    (linear : 2*IsLocalRing.residue T W+1=0)
    (r0 : IsLocalRing.residue T (d 0)=1+IsLocalRing.residue T U)
    (r1 : IsLocalRing.residue T (d 1)=1+2*IsLocalRing.residue T U)
    (r2 : IsLocalRing.residue T (d 2)=921) (r3 : IsLocalRing.residue T (d 3)=2)
    (r4 : IsLocalRing.residue T (d 4)=1) (r5 : IsLocalRing.residue T (d 5)=1)
    (van : ordinaryDeckMinor (x:K) (U:K) (V:K) (fun j=>(d j:K))=0) : False := by
  let ρ:=IsLocalRing.residue T
  let h:=oneHead W Q
  let a:=fun j : Fin 6=>ρ (d j)
  have nvbar : ρ V≠0:=by rw [center];exact one_ne_zero
  have ncbar : ρ (2*V-1)≠0:=by norm_num [ρ,center,map_ofNat]
  have n2bar : ρ (V-2)≠0:=by norm_num [ρ,center,map_ofNat]
  have np1 : headP1 (V:K)≠0:=by
    unfold headP1
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num : (-2:K)≠0) (coe_ne_zero_of_residue_ne T V nvbar))
        (coe_ne_zero_of_residue_ne T (2*V-1) ncbar))
      (coe_ne_zero_of_residue_ne T (V-2) n2bar)
  have hm : h.map T.subtype=oneHead (W:K) (Q:K):=by
    apply Head4.eq_fields
    all_goals simp [h,oneHead,Head4.map]
  have norm : scaleHead (((x:K)*headP1 (V:K))⁻¹) (signedHead (x:K) (V:K))=h.map T.subtype:=by
    rw [hm,normalize_one_head (x:K) (V:K) nx np1,←wval,←qval]
  obtain ⟨r,fit,rv,h1⟩:=one_linear_integral_head_divided T x W Q t C H J small hH hJ near relation tp linear
  have nxT : x≠0:=by intro z;exact nx (by rw [z];rfl)
  have z:=ordinary_divided_head_reduction_zero T.subtype ρ (fun _ _ e=>Subtype.ext e)
    x U V d h r (((x:K)*headP1 (V:K))⁻¹) norm van nxT fit
  change ordinaryHeadMinorDiv (ρ x) (ρ U) (ρ V) a (h.map ρ) (ρ r)=0 at z
  rw [small,center] at z
  exact one_linear_divided_deck_ne (ρ U) a (h.map ρ) (ρ r) hp orientation
    r0 r1 r2 r3 r4 r5 h1 rv z

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
