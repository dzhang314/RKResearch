module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroGenericIntegralRatios
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroGenericCross
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The degree-eight zero factor pays all six normalized ordinary
clock units, and retains the exact third clock 1−xL. This first-order
coordinate is the only remaining input to the incidence jet. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4 ZeroGuards

private theorem value_live {R : Type*} [Field R] (hp : (1031:R)=0)
    (n k q : R) (e : n*k=1+1031*q) : n≠0 := by
  intro z
  rw [z,zero_mul,hp,zero_mul,add_zero] at e
  exact zero_ne_one e

variable {K : Type*} [Field K]

theorem zero_generic_middle_clocks (T : ValuationSubring K) (x a t W L R : T)
    (c4 c5 edge : K) (P : IntegralPencil T x c4 c5 edge)
    (small : IsLocalRing.residue T x=0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (na : IsLocalRing.residue T a≠0)
    (root : genericG (IsLocalRing.residue T W*(IsLocalRing.residue T W+1))=0)
    (fit : 2*IsLocalRing.residue T t=(IsLocalRing.residue T W)^2)
    (lfit : planeR (IsLocalRing.residue T W)*IsLocalRing.residue T L=
      IsLocalRing.residue T a*planeP (IsLocalRing.residue T W))
    (rfit : 840*(2*IsLocalRing.residue T W+1)*IsLocalRing.residue T R=
      -2*zeroGenericL (IsLocalRing.residue T W))
    (L0 : P.l0.map (IsLocalRing.residue T)=e0)
    (L1 : P.l1.map (IsLocalRing.residue T)=⟨0,IsLocalRing.residue T L,IsLocalRing.residue T a,0⟩)
    (R0 : P.r0.map (IsLocalRing.residue T)=⟨IsLocalRing.residue T t,IsLocalRing.residue T W,1,0⟩)
    (R1 : P.r1.map (IsLocalRing.residue T)=⟨-IsLocalRing.residue T R,0,IsLocalRing.residue T W,2⟩) :
    ∃ A4 A5 : T, (A4:K)=(x:K)*c4 ∧ (A5:K)=(x:K)*c5 ∧
      IsLocalRing.residue T A4=1 ∧ IsLocalRing.residue T A5≠0 := by
  let ρ:=IsLocalRing.residue T
  let d4:=crossDen (readPair P.l0 P.r0) (readPair P.l0 P.r1)
  let n4:=crossNum x (readPair P.l0 P.r0) (readPair P.l0 P.r1)
  let d5:=crossDen (readPair P.l0 P.r0) (readPair P.l1 P.r0)
  let n5:=crossNum x (readPair P.l0 P.r0) (readPair P.l1 P.r0)
  obtain ⟨D4,N4⟩:=zero_generic_front_cross (ρ t) (ρ W) (ρ R) hp fit rfit
  obtain ⟨D5,N5⟩:=zero_generic_rear_cross_live (ρ a) (ρ t) (ρ W) (ρ L) hp na fit root lfit
  have d40 : ρ d4=10752*(240*(ρ W*(ρ W+1))+45):=by
    unfold d4
    rw [map_crossDen,map_readPair,map_readPair,L0,R0,R1]
    exact D4
  have n40 : ρ n4=10752*(240*(ρ W*(ρ W+1))+45):=by
    unfold n4
    rw [map_crossNum,map_readPair,map_readPair,small,L0,R0,R1]
    exact N4
  have d5Live : ρ d5≠0:=by
    unfold d5
    rw [map_crossDen,map_readPair,map_readPair,L0,L1,R0]
    exact D5
  have n5Live : ρ n5≠0:=by
    unfold n5
    rw [map_crossNum,map_readPair,map_readPair,small,L0,L1,R0]
    exact N5
  have n10752 : (10752:IsLocalRing.ResidueField T)≠0:=value_live hp _ 7 73 (by norm_num)
  have fLive : (10752:IsLocalRing.ResidueField T)*(240*(ρ W*(ρ W+1))+45)≠0:=
    mul_ne_zero n10752 (zero_generic_simple_units (ρ W) hp root).2.2.2.2.1
  have d4Live : ρ d4≠0:=by rw [d40];exact fLive
  obtain ⟨A4,z4,r4⟩:=integral_quotient_of_fit T d4 n4 ((x:K)*c4) P.scaled_clocks.1 d4Live
  obtain ⟨A5,z5,r5⟩:=integral_quotient_of_fit T d5 n5 ((x:K)*c5) P.scaled_clocks.2 d5Live
  have a4 : ρ A4=1:=by rw [r4,n40,d40,div_self fLive]
  have a5 : ρ A5≠0:=by rw [r5];exact div_ne_zero n5Live d5Live
  exact ⟨A4,A5,z4,z5,a4,a5⟩

variable [CharZero K]

theorem zero_generic_clock_deck (T : ValuationSubring K) (x a b V W t Q J : T)
    (c4 c5 edge alpha delta : K) (D : LiftedChart T x a b (1-alpha))
    (family : RealizedRearFamily (x:K) (a:K) (b:K) c4 c5 edge alpha delta (V:K))
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (na : IsLocalRing.residue T a≠0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (center : IsLocalRing.residue T V=0)
    (tval : (t:K)=zeroT (x:K) (V:K)) (qval : (Q:K)=zeroQ (x:K) (V:K))
    (relation : 2*t-Q^2=x*J*Q*t) (q0 : IsLocalRing.residue T Q=IsLocalRing.residue T W)
    (h : D.h=zeroHead t Q) (rh : D.rh=zeroRhat Q) (rz : D.rz=zeroRz x J)
    (lam : D.lam=zeroLam (x:K) (Q:K) delta) (nu : D.nu=zeroNu (t:K) (Q:K) delta)
    (root : genericG (IsLocalRing.residue T W*(IsLocalRing.residue T W+1))=0) :
    ∃ L A3 A4 A5 A6 : T,
      (A3:K)=alpha ∧ (A4:K)=(x:K)*c4 ∧ (A5:K)=(x:K)*c5 ∧ (A6:K)=(x:K)-delta ∧
      A3=1-x*L ∧ IsLocalRing.residue T A4=1 ∧ IsLocalRing.residue T A5≠0 ∧
      IsLocalRing.residue T A6≠0 ∧ IsLocalRing.residue T A6+3≠0 ∧
      planeR (IsLocalRing.residue T W)*IsLocalRing.residue T L=
        IsLocalRing.residue T a*planeP (IsLocalRing.residue T W) := by
  let ρ:=IsLocalRing.residue T
  have sx : ρ x=0:=small
  obtain ⟨fit,h0,rh0,rz0⟩:=zero_lifted_residue_heads T x a b W t Q J alpha D small relation q0 h rh rz
  obtain ⟨L,R,Eta,betaFit,ratio,nlam,etaValue,lfit,rfit,e1,e2⟩:=
    zero_generic_integral_ratios T x a b W t Q alpha delta D nx small na hp fit q0 root h0 rh0 rz0 lam nu
  let l:=Head4.comb 1 (leftStar x a b) L (frontHead x a b).shift
  have left:=first_ratio_left_head_map T x a b L alpha nx betaFit
  obtain ⟨P,l0,l1,r0,r1⟩:=zero_integral_pencil T x a b V t Q J R c4 c5 edge alpha delta D family
    nx center hp tval qval relation h rh rz lam nu ratio nlam l (x:K)⁻¹ left
  have L0 : P.l0.map ρ=e0:=by
    rw [l0,positiveBase,Head4.map_comb,Head4.map_shift]
    apply Head4.eq_fields
    all_goals simp [Head4.map,frontHead,Head4.shift,Head4.comb,Head4.e0,sx]
  have L1 : P.l1.map ρ=⟨0,ρ L,ρ a,0⟩:=by
    rw [l1]
    unfold l
    rw [Head4.map_comb,map_one,Head4.map_shift]
    apply Head4.eq_fields
    all_goals simp [Head4.comb,Head4.map,leftStar,frontHead,Head4.shift,sx]
  have H0 : D.h.map ρ=⟨ρ t,ρ W,1,0⟩:=h0
  have RH0 : D.rh.map ρ=⟨0,0,ρ W,2⟩:=rh0
  have RZ0 : D.rz.map ρ=⟨-1,0,0,0⟩:=rz0
  have R0 : P.r0.map ρ=⟨ρ t,ρ W,1,0⟩:=by
    rw [r0,positiveBase,Head4.map_comb,Head4.map_shift,H0]
    apply Head4.eq_fields
    all_goals simp [Head4.comb,Head4.shift,sx]
  have R1 : P.r1.map ρ=⟨-ρ R,0,ρ W,2⟩:=by
    rw [r1,Head4.map_comb,map_one,RH0,RZ0]
    apply Head4.eq_fields
    all_goals simp [Head4.comb]
  obtain ⟨A4,A5,z4,z5,r4,r5⟩:=zero_generic_middle_clocks T x a t W L R c4 c5 edge P
    small hp na root fit lfit rfit L0 L1 R0 R1
  let A3 : T:=1-x*L
  let A6 : T:=x-1+Eta
  have z3 : (A3:K)=alpha:=by
    change 1-(x:K)*(L:K)=alpha
    rw [betaFit]
    ring
  have z6 : (A6:K)=(x:K)-delta:=by
    change (x:K)-1+(Eta:K)=(x:K)-delta
    rw [etaValue]
    ring
  have r6 : ρ A6=ρ Eta-1:=by simp only [A6,map_add,map_sub,map_one,sx];ring
  have n6 : ρ A6≠0:=by rw [r6];exact e1
  have p6 : ρ A6+3≠0:=by
    rw [r6,show ρ Eta-1+3=ρ Eta+2 by ring]
    exact e2
  exact ⟨L,A3,A4,A5,A6,z3,z4,z5,z6,rfl,r4,r5,n6,p6,lfit⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
