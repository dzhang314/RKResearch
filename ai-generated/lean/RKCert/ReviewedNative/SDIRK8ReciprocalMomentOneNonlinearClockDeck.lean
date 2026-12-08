module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOneIntegralPencil
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Both nonlinear one-center roots have the complete integral clock
deck. At residue z²=5, its last two clocks are both 27+12*z. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {K : Type*} [Field K]

theorem one_nonlinear_middle_clocks (T : ValuationSubring K) (x a W L R : T)
    (c4 c5 edge : K) (P : IntegralPencil T x c4 c5 edge)
    (small : IsLocalRing.residue T x=0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (na : IsLocalRing.residue T a≠0) (root : (8*IsLocalRing.residue T W+4)^2=5)
    (lfit : 2*(8*IsLocalRing.residue T W+4)*IsLocalRing.residue T L=
      IsLocalRing.residue T a*(1-(8*IsLocalRing.residue T W+4)))
    (rfit : 16*IsLocalRing.residue T R=3-(8*IsLocalRing.residue T W+4))
    (L0 : P.l0.map (IsLocalRing.residue T)=e0)
    (L1 : P.l1.map (IsLocalRing.residue T)=⟨0,IsLocalRing.residue T L,IsLocalRing.residue T a,0⟩)
    (R0 : P.r0.map (IsLocalRing.residue T)=⟨IsLocalRing.residue T W,1,0,0⟩)
    (R1 : P.r1.map (IsLocalRing.residue T)=⟨-IsLocalRing.residue T R,0,1,0⟩) :
    ∃ A4 A5 : T, (A4:K)=(x:K)*c4 ∧ (A5:K)=(x:K)*c5 ∧
      IsLocalRing.residue T A4=1 ∧
      IsLocalRing.residue T A5=27+12*(8*IsLocalRing.residue T W+4) := by
  let ρ:=IsLocalRing.residue T
  let d4:=crossDen (readPair P.l0 P.r0) (readPair P.l0 P.r1)
  let n4:=crossNum x (readPair P.l0 P.r0) (readPair P.l0 P.r1)
  let d5:=crossDen (readPair P.l0 P.r0) (readPair P.l1 P.r0)
  let n5:=crossNum x (readPair P.l0 P.r0) (readPair P.l1 P.r0)
  obtain ⟨D4,N4⟩:=one_nonlinear_front_cross (ρ W) (ρ R) rfit
  obtain ⟨D5,N5⟩:=one_nonlinear_rear_cross_fit (ρ a) (ρ W) (ρ L) hp na root lfit
  have d40 : ρ d4=2822400:=by
    unfold d4
    rw [map_crossDen,map_readPair,map_readPair,L0,R0,R1]
    exact D4
  have n40 : ρ n4=2822400:=by
    unfold n4
    rw [map_crossNum,map_readPair,map_readPair,small,L0,R0,R1]
    exact N4
  have d5Live : ρ d5≠0:=by
    unfold d5
    rw [map_crossDen,map_readPair,map_readPair,L0,L1,R0]
    exact D5
  have n50 : ρ n5=(27+12*(8*ρ W+4))*ρ d5:=by
    unfold n5 d5
    rw [map_crossNum,map_crossDen,map_readPair,map_readPair,small,L0,L1,R0]
    exact N5
  have d4Live : ρ d4≠0:=by rw [d40];exact (one_nonlinear_constants hp).2.1
  obtain ⟨A4,z4,r4⟩:=integral_quotient_of_fit T d4 n4 ((x:K)*c4) P.scaled_clocks.1 d4Live
  obtain ⟨A5,z5,r5⟩:=integral_quotient_of_fit T d5 n5 ((x:K)*c5) P.scaled_clocks.2 d5Live
  have a4 : ρ A4=1:=by rw [r4,n40,d40,div_self (one_nonlinear_constants hp).2.1]
  have a5 : ρ A5=27+12*(8*ρ W+4):=by
    rw [r5]
    exact (div_eq_iff d5Live).2 n50
  exact ⟨A4,A5,z4,z5,a4,a5⟩

variable [CharZero K]

theorem one_nonlinear_clock_deck (T : ValuationSubring K) (x a b V W Q t C : T)
    (c4 c5 edge alpha delta : K) (D : LiftedChart T x a b (1-alpha))
    (family : RealizedRearFamily (x:K) (a:K) (b:K) c4 c5 edge alpha delta (V:K))
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (na : IsLocalRing.residue T a≠0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (center : IsLocalRing.residue T V=1) (n1 : (V:K)-1≠0) (n2 : (V:K)-2≠0)
    (wval : (W:K)=oneW (x:K) (V:K)) (qval : (Q:K)=oneQ (x:K) (V:K))
    (relation : Q=W^2*t) (tp : t=x^3*C)
    (h : D.h=oneHead W Q) (rh : D.rh=oneRhat Q) (rz : D.rz=oneRz W Q t)
    (lam : D.lam=oneLam (x:K) (W:K) (Q:K) delta) (nu : D.nu=oneNu (W:K) delta)
    (root : (8*IsLocalRing.residue T W+4)^2=5) :
    ∃ A3 A4 A5 A6 : T,
      (A3:K)=alpha ∧ (A4:K)=(x:K)*c4 ∧ (A5:K)=(x:K)*c5 ∧ (A6:K)=(x:K)-delta ∧
      IsLocalRing.residue T A3=1 ∧ IsLocalRing.residue T A4=1 ∧
      IsLocalRing.residue T A5=27+12*(8*IsLocalRing.residue T W+4) ∧
      IsLocalRing.residue T A6=27+12*(8*IsLocalRing.residue T W+4) := by
  let ρ:=IsLocalRing.residue T
  have sx : ρ x=0 := small
  obtain ⟨q0,h0,rh0,rz0⟩:=one_lifted_residue_heads T x a b W Q t C alpha D small relation tp h rh rz
  obtain ⟨L,R,Eta,betaFit,ratio,nlam,etaValue,lfit,rfit,eta0⟩:=
    one_nonlinear_integral_ratios T x a b W Q alpha delta D nx small na hp q0 root h0 rh0 rz0 lam nu
  let l:=Head4.comb 1 (leftStar x a b) L (frontHead x a b).shift
  have left:=first_ratio_left_head_map T x a b L alpha nx betaFit
  obtain ⟨P,l0,l1,r0,r1⟩:=one_integral_pencil T x a b V W Q t R c4 c5 edge alpha delta D family
    nx center n1 n2 wval qval relation h rh rz lam nu ratio nlam l (x:K)⁻¹ left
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
  have h0' : D.h.map ρ=⟨ρ W,1,0,0⟩ := h0
  have R0 : P.r0.map ρ=⟨ρ W,1,0,0⟩:=by
    rw [r0,positiveBase,Head4.map_comb,Head4.map_shift,h0']
    apply Head4.eq_fields
    all_goals simp [Head4.comb,Head4.shift,sx]
  have R1 : P.r1.map ρ=⟨-ρ R,0,1,0⟩:=by
    rw [r1,Head4.map_comb,map_one,rh0,rz0]
    apply Head4.eq_fields
    all_goals simp [Head4.comb,Head4.e2]
  obtain ⟨A4,A5,z4,z5,r4,r5⟩:=one_nonlinear_middle_clocks T x a W L R c4 c5 edge P
    small hp na root lfit rfit L0 L1 R0 R1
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
  have r3 : ρ A3=1:=by simp only [A3,map_sub,map_one,map_mul,sx,zero_mul,sub_zero]
  have eta0' : ρ Eta=28+12*(8*ρ W+4) := eta0
  have r6 : ρ A6=27+12*(8*ρ W+4):=by
    simp only [A6,map_add,map_sub,map_one,sx,zero_sub,eta0']
    ring
  exact ⟨A3,A4,A5,A6,z3,z4,z5,z6,r3,r4,r5,r6⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
