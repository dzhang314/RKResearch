module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroBMiddle
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroBIntegralRatios
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroExceptionalPencil
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! B-factor original clock deck. Its third residue is two, all other
clock residues are units, and the last plus three is a unit. The
six-clock ordinary incidence therefore closes this branch. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {K : Type*} [Field K] [CharZero K]

theorem zero_B_clock_deck (T : ValuationSubring K) (x a b V W t Q J : T)
    (c4 c5 edge alpha delta : K) (D : LiftedChart T x a b (1-alpha))
    (family : RealizedRearFamily (x:K) (a:K) (b:K) c4 c5 edge alpha delta (V:K))
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (na : IsLocalRing.residue T a≠0) (a0 : IsLocalRing.residue T a=360) (b0 : IsLocalRing.residue T b=228)
    (hp : (1031:IsLocalRing.ResidueField T)=0) (center : IsLocalRing.residue T V=0)
    (wval : (W:K)=zeroW (x:K) (V:K)) (tval : (t:K)=zeroT (x:K) (V:K))
    (qval : (Q:K)=zeroQ (x:K) (V:K)) (jval : (J:K)=zeroK (V:K))
    (relation : 2*t-Q^2=x*J*Q*t) (q0 : IsLocalRing.residue T Q=IsLocalRing.residue T W)
    (h : D.h=zeroHead t Q) (rh : D.rh=zeroRhat Q) (rz : D.rz=zeroRz x J)
    (lam : D.lam=zeroLam (x:K) (Q:K) delta) (nu : D.nu=zeroNu (t:K) (Q:K) delta)
    (root : 5*(IsLocalRing.residue T W*(IsLocalRing.residue T W+1))+1=0) :
    ∃ A3 A4 A5 A6 : T,
      (A3:K)=alpha ∧ (A4:K)=(x:K)*c4 ∧ (A5:K)=(x:K)*c5 ∧ (A6:K)=(x:K)-delta ∧
      IsLocalRing.residue T A3=2 ∧ IsLocalRing.residue T A4≠0 ∧ IsLocalRing.residue T A5≠0 ∧
      IsLocalRing.residue T A6≠0 ∧ 3+IsLocalRing.residue T A6≠0 ∧ (D.h.map (IsLocalRing.residue T)).eval 0≠0 := by
  let ρ:=IsLocalRing.residue T
  obtain ⟨fit,h0,rh0,rz0⟩:=zero_lifted_residue_heads T x a b W t Q J alpha D small relation q0 h rh rz
  obtain ⟨n0,n3⟩:=zero_B_actual_jets T x a b V W t Q J alpha D nx small na center hp
    wval tval qval jval h rh rz root
  have live:=zero_exception_actual_second_ne T x a b W t alpha D small na hp fit (Or.inr root) h0 rh0 rz0
  obtain ⟨I,c,B,R,Eta,iv,corr,bv,bb0,ratio,nlam,rfit,etaValue,eta0⟩:=zero_B_integral_ratios T x a b W t Q alpha delta D
    nx small hp fit q0 root live lam nu n0 n3
  obtain ⟨P0,l0,l1,_L0,_L1,R0,R1⟩:=zero_exception_pencil T x a b V W t Q J I R c4 c5 edge alpha delta D family
    nx small center hp tval qval relation h rh rz lam nu iv ratio nlam h0 rh0 rz0
  let P:=P0.leftRebase 1 (-(a-1)*x) 0 1
  have shapes:=half_linear_left_shapes x a b I c corr
  have left1 : P.l1=linearLeftAlt x b (a*c) (2*b*c):=by
    have eq : P.l1=P0.l1:=by
      apply Head4.eq_fields
      all_goals simp [P,IntegralPencil.leftRebase,Head4.comb]
    rw [eq,l1]
    exact shapes.1
  have left0 : P.l0=linearLeftBase x a b (-(a-1)*a*c) (b*(a-2)-2*(a-1)*b*c*x):=by
    change Head4.comb 1 P0.l0 (-(a-1)*x) P0.l1=_
    rw [l0,l1]
    exact shapes.2
  have R0' : P.r0.map ρ=⟨ρ t,ρ W,1,0⟩:=R0
  have R1' : P.r1.map ρ=⟨-ρ R,0,ρ W,2⟩:=R1
  obtain ⟨A4,A5,z4,z5,r4,r5⟩:=zero_B_middle_clocks T x a b t W R (-(a-1)*a*c)
    (b*(a-2)-2*(a-1)*b*c*x) (a*c) (2*b*c) c4 c5 edge P nx small hp a0 b0 fit root rfit
    left0 left1 R0' R1'
  let A3 : T:=1-B
  let A6 : T:=x-1+Eta
  have z3 : (A3:K)=alpha:=by
    change 1-(B:K)=alpha
    rw [bv]
    ring
  have z6 : (A6:K)=(x:K)-delta:=by
    change (x:K)-1+(Eta:K)=(x:K)-delta
    rw [etaValue]
    ring
  have sx : ρ x=0 := small
  have bbar : ρ B= -1 := bb0
  have etabar : ρ Eta= -26-60*(2*ρ W+1) := eta0
  have r3 : ρ A3=2:=by simp only [A3,map_sub,map_one,bbar];ring
  have r6 : ρ A6= -27-60*(2*ρ W+1):=by
    simp only [A6,map_add,map_sub,map_one,sx,etabar]
    ring
  obtain ⟨nl,plus⟩:=zero_B_last_units (ρ W) hp root
  have m : (D.h.map ρ).eval 0≠0:=by
    rw [h0,(zero_B_base_reads (ρ t) (ρ W) fit root).1]
    exact zero_exception_constant_ne hp _ 28 73 (by norm_num)
  exact ⟨A3,A4,A5,A6,z3,z4,z5,z6,r3,r4,by rw [r5];exact nl,by rw [r6];exact nl,
    by rw [r6];exact plus,m⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
