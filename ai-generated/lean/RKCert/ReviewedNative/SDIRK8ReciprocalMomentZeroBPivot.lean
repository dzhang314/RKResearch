module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroBReads
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfLinearMiddlePivot
import RKCert.ReviewedNative.SDIRK8ReciprocalMomentFirstRatioPencil
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The B pivot has a live residue at its first strict slot. The
same exact rank-one elimination as the half-linear case produces
all three zero bottom-right reads and a live fourth right moment. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {K : Type*} [Field K]

theorem zero_B_rear_clock (T : ValuationSubring K) (x t W : T)
    (c4 c5 edge : K) (P : IntegralPencil T x c4 c5 edge)
    (small : IsLocalRing.residue T x=0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (fit : 2*IsLocalRing.residue T t=(IsLocalRing.residue T W)^2)
    (root : 5*(IsLocalRing.residue T W*(IsLocalRing.residue T W+1))+1=0)
    (l0 : P.l0.map (IsLocalRing.residue T)=e0) (l1 : P.l1.map (IsLocalRing.residue T)=e1)
    (r0 : P.r0.map (IsLocalRing.residue T)=⟨IsLocalRing.residue T t,IsLocalRing.residue T W,1,0⟩) :
    ∃ A5 : T, (A5:K)=(x:K)*c5 ∧ IsLocalRing.residue T A5= -27-60*(2*IsLocalRing.residue T W+1) := by
  let ρ:=IsLocalRing.residue T
  have sx : ρ x=0 := small
  have L0 : P.l0.map ρ=e0 := l0
  have L1 : P.l1.map ρ=e1 := l1
  have R0 : P.r0.map ρ=⟨ρ t,ρ W,1,0⟩ := r0
  let den:=crossDen (readPair P.l0 P.r0) (readPair P.l1 P.r0)
  let num:=crossNum x (readPair P.l0 P.r0) (readPair P.l1 P.r0)
  obtain ⟨D,N⟩:=zero_B_rear_cross (ρ t) (ρ W) fit root
  have d0 : ρ den=112896*(9-20*(2*ρ W+1)):=by
    unfold den
    rw [map_crossDen,map_readPair,map_readPair,L0,L1,R0]
    exact D
  have n0 : ρ num=(-27-60*(2*ρ W+1))*ρ den:=by
    unfold num den
    rw [map_crossNum,map_crossDen,map_readPair,map_readPair,sx,L0,L1,R0]
    exact N
  have live : ρ den≠0:=by rw [d0];exact zero_B_rear_scalar_ne (ρ W) hp root
  obtain ⟨A5,v5,r5⟩:=integral_quotient_of_fit T den num ((x:K)*c5) P.scaled_clocks.2 live
  exact ⟨A5,v5,r5.trans ((div_eq_iff live).2 n0)⟩

theorem zero_B_pivot_data (T : ValuationSubring K) (x t W R : T)
    (c4 c5 edge : K) (P : IntegralPencil T x c4 c5 edge)
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (fit : 2*IsLocalRing.residue T t=(IsLocalRing.residue T W)^2)
    (root : 5*(IsLocalRing.residue T W*(IsLocalRing.residue T W+1))+1=0)
    (right : 60*IsLocalRing.residue T R=3*(2*IsLocalRing.residue T W+1)-2)
    (l0 : P.l0.map (IsLocalRing.residue T)=e0) (l1 : P.l1.map (IsLocalRing.residue T)=e1)
    (r0 : P.r0.map (IsLocalRing.residue T)=⟨IsLocalRing.residue T t,IsLocalRing.residue T W,1,0⟩)
    (r1 : P.r1.map (IsLocalRing.residue T)=⟨-IsLocalRing.residue T R,0,IsLocalRing.residue T W,2⟩) :
    ∃ (lam : T) (Q : Head4 T), IsUnit lam ∧ IsLocalRing.residue T (Q.eval 3)≠0 ∧
      (readPair (Head4.comb 1 P.l1 (-lam) P.l0) Q).m=0 ∧
      (readPair (Head4.comb 1 P.l1 (-lam) P.l0) Q).n=0 ∧
      (readPair (Head4.comb 1 P.l1 (-lam) P.l0) Q).c=0 ∧
      (readPair P.l0 Q).m=x*(readPair P.l0 Q).n ∧
      (x:K)*c4*((readPair P.l0 Q).n:K)=((readPair P.l0 Q).c:K) := by
  let ρ:=IsLocalRing.residue T
  have sx : ρ x=0 := small
  have L0 : P.l0.map ρ=e0 := l0
  have L1 : P.l1.map ρ=e1 := l1
  have R0 : P.r0.map ρ=⟨ρ t,ρ W,1,0⟩ := r0
  have R1 : P.r1.map ρ=⟨-ρ R,0,ρ W,2⟩ := r1
  let h : Head4 (IsLocalRing.ResidueField T):=⟨ρ t,ρ W,1,0⟩
  let g : Head4 (IsLocalRing.ResidueField T):=⟨-ρ R,0,ρ W,2⟩
  have h00 : ρ (strictSlot x (readPair P.l0 P.r0))= -h.eval 0:=by
    rw [map_strictSlot,map_readPair,sx,L0,R0]
    simp [strictSlot,readPair,Head4.e0,h]
  have h10 : ρ (strictSlot x (readPair P.l1 P.r0))= -h.eval 1:=by
    rw [map_strictSlot,map_readPair,sx,L1,R0]
    simp [strictSlot,readPair,Head4.e1,h]
  have h01 : ρ (strictSlot x (readPair P.l0 P.r1))= -g.eval 0:=by
    rw [map_strictSlot,map_readPair,sx,L0,R1]
    simp [strictSlot,readPair,Head4.e0,g]
  have mass : h.eval 0=2688:=(zero_B_base_reads (ρ t) (ρ W) fit root).1
  have live : ρ (strictSlot x (readPair P.l0 P.r0))≠0:=by
    rw [h00,mass]
    exact neg_ne_zero.mpr (zero_exception_constant_ne hp _ 28 73 (by norm_num))
  obtain ⟨lam,k,lf,rf,_lr,_kr⟩:=P.pivot_coefficients live
  have lfit:=congrArg ρ lf
  have rfit:=congrArg ρ rf
  rw [map_mul,h10,h00] at lfit
  rw [map_mul,h01,h00] at rfit
  have lfit0 : ρ lam*h.eval 0=h.eval 1:=by linear_combination lfit
  have rfit0 : ρ k*h.eval 0=g.eval 0:=by linear_combination rfit
  obtain ⟨ll,qmoment⟩:=zero_B_pivot_residue (ρ t) (ρ W) (ρ R) (ρ lam) (ρ k) hp fit root right lfit0 rfit0
  have lu:=residue_ne_isUnit T lam ll
  let Q:=Head4.comb 1 P.r1 (-k) P.r0
  have qm : Q.map ρ=Head4.comb 1 g (-(ρ k)) h:=by
    simp only [Q,Head4.map_comb,map_one,map_neg]
    rw [R1,R0]
  have q3 : 5*ρ (Q.eval 3)= -4:=by
    rw [Head4.map_eval,qm]
    exact qmoment
  have qlive : ρ (Q.eval 3)≠0:=by
    intro gone
    rw [gone,mul_zero] at q3
    exact neg_ne_zero.mpr (zero_exception_constant_ne hp _ 258 1 (by norm_num)) q3.symm
  have nxT : x≠0:=by intro z;exact nx (by rw [z];rfl)
  have hnonzero : strictSlot x (readPair P.l0 P.r0)≠0:=by
    intro z
    exact live (by rw [z,map_zero])
  have gate:=rank_one_pivot_eliminate x lam k P.l0 P.l1 P.r0 P.r1 nxT (P.gate nx) hnonzero lf rf
  dsimp only at gate
  obtain ⟨_zl,zr,_zs,m0,n0,c0,base⟩:=gate
  let Pq:=P.rightRebase 1 0 (-k) 1
  have er0 : Pq.r0=P.r0:=by
    apply Head4.eq_fields
    all_goals simp [Pq,IntegralPencil.rightRebase,Head4.comb]
  have er1 : Pq.r1=Q:=by
    apply Head4.eq_fields
    all_goals simp [Pq,IntegralPencil.rightRebase,Q,Head4.comb]
    all_goals ring
  have liveq : ρ (strictSlot x (readPair Pq.l0 Pq.r0))≠0:=by
    rw [er0]
    exact live
  have zeroq : strictSlot x (readPair Pq.l0 Pq.r1)=0:=by
    rw [er1]
    exact zr
  have front:=integral_front_after_zero T x c4 c5 edge Pq liveq zeroq
  rw [er1] at front
  exact ⟨lam,Q,lu,qlive,m0,n0,c0,base,front⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
