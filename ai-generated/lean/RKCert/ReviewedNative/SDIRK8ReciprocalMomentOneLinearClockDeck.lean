module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOneLinearRatios
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOneIntegralPencil
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! After the one-linear cofactor jet, both actual middle clocks
have live ordinary cross denominators. The front read uses the
same two supported left legs in reversed order. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4 PrincipalPower

section Ring
variable {R : Type*} [CommRing R]

theorem one_linear_rear_cross (w : R) (linear : 2*w+1=0) :
    crossDen (readPair (e0:Head4 R) ⟨w,1,0,0⟩) (readPair e1 ⟨w,1,0,0⟩)=11289600 ∧
    crossNum 0 (readPair (e0:Head4 R) ⟨w,1,0,0⟩) (readPair e1 ⟨w,1,0,0⟩)=11289600 := by
  constructor
  · norm_num [crossDen,readPair,Head4.eval,Head4.e0,Head4.e1,massMoment]
    linear_combination 67737600*w*linear
  · norm_num [crossNum,strictSlot,readPair,Head4.eval,Head4.e0,Head4.e1,massMoment]
    linear_combination -(33868800*(2*w+1))*linear

theorem one_linear_front_cross (w r : R) (linear : 2*w+1=0) (fit : 6*r=1) :
    crossDen (readPair (e1:Head4 R) ⟨w,1,0,0⟩) (readPair e1 ⟨-r,0,1,0⟩)=188160 ∧
    crossNum 0 (readPair (e1:Head4 R) ⟨w,1,0,0⟩) (readPair e1 ⟨-r,0,1,0⟩)=2*188160 := by
  constructor
  · norm_num [crossDen,readPair,Head4.eval,Head4.e1,massMoment]
    linear_combination 1881600*fit+2257920*linear
  · norm_num [crossNum,strictSlot,readPair,Head4.eval,Head4.e1,massMoment]
    linear_combination 3763200*fit+4515840*linear

end Ring

private theorem value_live {R : Type*} [Field R] (hp : (1031:R)=0)
    (n k q : R) (e : n*k=1+1031*q) : n≠0 := by
  intro z
  rw [z,zero_mul,hp,zero_mul,add_zero] at e
  exact zero_ne_one e

variable {K : Type*} [Field K]

theorem one_unit_left_head_map (T : ValuationSubring K) (x a b I : T) (alpha : K)
    (fit : (I:K)*(1-alpha)=1) :
    (Head4.comb 1 (frontHead x a b).shift (x*I) (leftStar x a b)).map T.subtype=
      scaleHead (I:K) (leftShift alpha (frontHead (x:K) (a:K) (b:K))) := by
  have lm : (Head4.comb 1 (frontHead x a b).shift (x*I) (leftStar x a b)).map T.subtype=
      Head4.comb 1 (frontHead (x:K) (a:K) (b:K)).shift ((x:K)*(I:K)) (leftStar (x:K) (a:K) (b:K)):=by
    apply Head4.eq_fields
    all_goals simp [Head4.map,Head4.comb,Head4.shift,frontHead,leftStar]
    exact Or.inl (Or.inl (Or.inl rfl))
  rw [lm,front_shift_split]
  apply Head4.eq_fields
  all_goals simp only [Head4.comb,scaleHead,mul_add,←mul_assoc,fit,one_mul]
  all_goals ring

theorem one_linear_middle_clocks (T : ValuationSubring K) (x W R : T)
    (c4 c5 edge : K) (P : IntegralPencil T x c4 c5 edge)
    (small : IsLocalRing.residue T x=0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (linear : 2*IsLocalRing.residue T W+1=0) (fit : 6*IsLocalRing.residue T R=1)
    (L0 : P.l0.map (IsLocalRing.residue T)=e0) (L1 : P.l1.map (IsLocalRing.residue T)=e1)
    (R0 : P.r0.map (IsLocalRing.residue T)=⟨IsLocalRing.residue T W,1,0,0⟩)
    (R1 : P.r1.map (IsLocalRing.residue T)=⟨-IsLocalRing.residue T R,0,1,0⟩) :
    ∃ A4 A5 : T, (A4:K)=(x:K)*c4 ∧ (A5:K)=(x:K)*c5 ∧
      IsLocalRing.residue T A4=2 ∧ IsLocalRing.residue T A5=1 := by
  let ρ:=IsLocalRing.residue T
  let d5:=crossDen (readPair P.l0 P.r0) (readPair P.l1 P.r0)
  let n5:=crossNum x (readPair P.l0 P.r0) (readPair P.l1 P.r0)
  obtain ⟨D5,N5⟩:=one_linear_rear_cross (ρ W) linear
  have d50 : ρ d5=11289600:=by
    unfold d5
    rw [map_crossDen,map_readPair,map_readPair,L0,L1,R0]
    exact D5
  have n50 : ρ n5=11289600:=by
    unfold n5
    rw [map_crossNum,map_readPair,map_readPair,small,L0,L1,R0]
    exact N5
  have fiveLive : (11289600:IsLocalRing.ResidueField T)≠0:=value_live hp _ 543 5945929 (by norm_num)
  have d5Live : ρ d5≠0:=by rw [d50];exact fiveLive
  obtain ⟨A5,z5,r5⟩:=integral_quotient_of_fit T d5 n5 ((x:K)*c5) P.scaled_clocks.2 d5Live
  have a5 : ρ A5=1:=by rw [r5,n50,d50,div_self fiveLive]
  let S:=P.leftRebase 0 1 1 0
  have swap : S.l0=P.l1:=by
    apply Head4.eq_fields
    all_goals simp [S,IntegralPencil.leftRebase,Head4.comb]
  have SL0 : S.l0.map ρ=e1:=by rw [swap];exact L1
  have SR0 : S.r0.map ρ=⟨ρ W,1,0,0⟩:=R0
  have SR1 : S.r1.map ρ=⟨-ρ R,0,1,0⟩:=R1
  let d4:=crossDen (readPair S.l0 S.r0) (readPair S.l0 S.r1)
  let n4:=crossNum x (readPair S.l0 S.r0) (readPair S.l0 S.r1)
  obtain ⟨D4,N4⟩:=one_linear_front_cross (ρ W) (ρ R) linear fit
  have d40 : ρ d4=188160:=by
    unfold d4
    rw [map_crossDen,map_readPair,map_readPair,SL0,SR0,SR1]
    exact D4
  have n40 : ρ n4=2*188160:=by
    unfold n4
    rw [map_crossNum,map_readPair,map_readPair,small,SL0,SR0,SR1]
    exact N4
  have fourLive : (188160:IsLocalRing.ResidueField T)≠0:=value_live hp _ 619 112969 (by norm_num)
  have d4Live : ρ d4≠0:=by rw [d40];exact fourLive
  obtain ⟨A4,z4,r4⟩:=integral_quotient_of_fit T d4 n4 ((x:K)*c4) S.scaled_clocks.1 d4Live
  have a4 : ρ A4=2:=by rw [r4,n40,d40,mul_div_cancel_right₀ _ fourLive]
  exact ⟨A4,A5,z4,z5,a4,a5⟩

variable [CharZero K]

theorem one_linear_clock_deck (T : ValuationSubring K) (x a b V W Q t C : T)
    (c4 c5 edge alpha delta : K) (D : LiftedChart T x a b (1-alpha))
    (family : RealizedRearFamily (x:K) (a:K) (b:K) c4 c5 edge alpha delta (V:K))
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (na : IsLocalRing.residue T a≠0) (a0 : IsLocalRing.residue T a=360)
    (hp : (1031:IsLocalRing.ResidueField T)=0)
    (center : IsLocalRing.residue T V=1) (n1 : (V:K)-1≠0) (n2 : (V:K)-2≠0)
    (wval : (W:K)=oneW (x:K) (V:K)) (qval : (Q:K)=oneQ (x:K) (V:K))
    (relation : Q=W^2*t) (tp : t=x^3*C)
    (h : D.h=oneHead W Q) (rh : D.rh=oneRhat Q) (rz : D.rz=oneRz W Q t)
    (lam : D.lam=oneLam (x:K) (W:K) (Q:K) delta) (nu : D.nu=oneNu (W:K) delta)
    (linear : 2*IsLocalRing.residue T W+1=0) :
    ∃ A3 A4 A5 A6 H J : T,
      (A3:K)=alpha ∧ (A4:K)=(x:K)*c4 ∧ (A5:K)=(x:K)*c5 ∧ (A6:K)=(x:K)-delta ∧
      IsLocalRing.residue T A3=921 ∧ IsLocalRing.residue T A4=2 ∧
      IsLocalRing.residue T A5=1 ∧ IsLocalRing.residue T A6=1 ∧
      2*H=1 ∧ 6*J=1 ∧ Near x 2 W (-H-J*x) := by
  let ρ:=IsLocalRing.residue T
  have sx : ρ x=0:=small
  obtain ⟨q0,h0,rh0,rz0⟩:=one_lifted_residue_heads T x a b W Q t C alpha D small relation tp h rh rz
  obtain ⟨H,J,hH,hJ,jet,j0,j3⟩:=one_linear_root_and_cofactor_jets T x a b W Q t C alpha D
    nx small na hp linear relation tp h rh rz
  obtain ⟨B,R,Eta,bval,b0,bLive,ratio,nlam,rfit,etaValue,eta0⟩:=
    one_linear_integral_ratios T x a b W Q alpha delta D nx small na a0 hp q0 linear
      h0 rh0 rz0 lam nu j0 j3
  let I:=unitReciprocal T B bLive
  have iv : (I:K)*(1-alpha)=1:=by
    rw [show (I:K)=(B:K)⁻¹ from coe_unitReciprocal T B bLive,←bval]
    exact inv_mul_cancel₀ (coe_ne_zero_of_residue_ne T B bLive)
  let l:=Head4.comb 1 (frontHead x a b).shift (x*I) (leftStar x a b)
  have left:=one_unit_left_head_map T x a b I alpha iv
  obtain ⟨P,l0,l1,r0,r1⟩:=one_integral_pencil T x a b V W Q t R c4 c5 edge alpha delta D family
    nx center n1 n2 wval qval relation h rh rz lam nu ratio nlam l (I:K) left
  have L0 : P.l0.map ρ=e0:=by
    rw [l0,positiveBase,Head4.map_comb,Head4.map_shift]
    apply Head4.eq_fields
    all_goals simp [Head4.map,frontHead,Head4.shift,Head4.comb,Head4.e0,sx]
  have L1 : P.l1.map ρ=e1:=by
    rw [l1]
    apply Head4.eq_fields
    all_goals simp [l,Head4.comb,Head4.map,leftStar,frontHead,Head4.shift,Head4.e1,sx]
  have H0 : D.h.map ρ=⟨ρ W,1,0,0⟩:=h0
  have R0 : P.r0.map ρ=⟨ρ W,1,0,0⟩:=by
    rw [r0,positiveBase,Head4.map_comb,Head4.map_shift,H0]
    apply Head4.eq_fields
    all_goals simp [Head4.comb,Head4.shift,sx]
  have R1 : P.r1.map ρ=⟨-ρ R,0,1,0⟩:=by
    rw [r1,Head4.map_comb,map_one,rh0,rz0]
    apply Head4.eq_fields
    all_goals simp [Head4.comb,Head4.e2]
  obtain ⟨A4,A5,z4,z5,r4,r5⟩:=one_linear_middle_clocks T x W R c4 c5 edge P
    small hp linear rfit L0 L1 R0 R1
  let A3 : T:=1-B
  let A6 : T:=x-1+Eta
  have z3 : (A3:K)=alpha:=by
    change 1-(B:K)=alpha
    rw [bval]
    ring
  have z6 : (A6:K)=(x:K)-delta:=by
    change (x:K)-1+(Eta:K)=(x:K)-delta
    rw [etaValue]
    ring
  have b0' : ρ B=1-921:=b0
  have eta0' : ρ Eta=2:=eta0
  have r3 : ρ A3=921:=by simp only [A3,map_sub,map_one,b0'];ring
  have r6 : ρ A6=1:=by simp only [A6,map_add,map_sub,map_one,sx,eta0'];ring
  exact ⟨A3,A4,A5,A6,H,J,z3,z4,z5,z6,r3,r4,r5,r6,hH,hJ,jet⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
