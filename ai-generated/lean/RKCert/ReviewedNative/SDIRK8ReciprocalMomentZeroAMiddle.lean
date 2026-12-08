module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroACross
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroExceptionalPencil
import Mathlib.Tactic.NormNum

@[expose] public section

/-! Actual A-factor middle clocks using the reversed supported left
legs at the front cross. Every denominator has a nonzero residue. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {K : Type*} [Field K]

theorem zero_A_middle_clocks (T : ValuationSubring K) (x W t R : T)
    (c4 c5 edge : K) (P : IntegralPencil T x c4 c5 edge)
    (small : IsLocalRing.residue T x=0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (fit : 2*IsLocalRing.residue T t=(IsLocalRing.residue T W)^2)
    (root : 3*(IsLocalRing.residue T W*(IsLocalRing.residue T W+1))+1=0)
    (rfit : 12*IsLocalRing.residue T R=2*IsLocalRing.residue T W+1)
    (L0 : P.l0.map (IsLocalRing.residue T)=e0) (L1 : P.l1.map (IsLocalRing.residue T)=e1)
    (R0 : P.r0.map (IsLocalRing.residue T)=⟨IsLocalRing.residue T t,IsLocalRing.residue T W,1,0⟩)
    (R1 : P.r1.map (IsLocalRing.residue T)=⟨-IsLocalRing.residue T R,0,IsLocalRing.residue T W,2⟩) :
    ∃ A4 A5 : T, (A4:K)=(x:K)*c4 ∧ (A5:K)=(x:K)*c5 ∧
      IsLocalRing.residue T A4=2 ∧ IsLocalRing.residue T A5=1 := by
  let ρ:=IsLocalRing.residue T
  let h : Head4 (IsLocalRing.ResidueField T):=⟨ρ t,ρ W,1,0⟩
  let g : Head4 (IsLocalRing.ResidueField T):=⟨-ρ R,0,ρ W,2⟩
  have hGone : h.eval 0=0:=(zero_A_base_reads (ρ t) (ρ W) fit root).1
  have hLive : h.eval 1≠0:=zero_A_next_mass_ne (ρ t) (ρ W) hp fit root
  let d5:=crossDen (readPair P.l0 P.r0) (readPair P.l1 P.r0)
  let n5:=crossNum x (readPair P.l0 P.r0) (readPair P.l1 P.r0)
  obtain ⟨D5,N5⟩:=zero_mass_rear_cross h hGone
  have d50 : ρ d5=(h.eval 1)^2:=by
    unfold d5
    rw [map_crossDen,map_readPair,map_readPair,L0,L1,R0]
    exact D5
  have n50 : ρ n5=(h.eval 1)^2:=by
    unfold n5
    rw [map_crossNum,map_readPair,map_readPair,small,L0,L1,R0]
    exact N5
  have dLive : ρ d5≠0:=by rw [d50];exact pow_ne_zero 2 hLive
  obtain ⟨A5,z5,r5⟩:=integral_quotient_of_fit T d5 n5 ((x:K)*c5) P.scaled_clocks.2 dLive
  have a5 : ρ A5=1:=by rw [r5,n50,d50,div_self (pow_ne_zero 2 hLive)]
  let S:=P.leftRebase 0 1 1 0
  have swap : S.l0=P.l1:=by
    apply Head4.eq_fields
    all_goals simp [S,IntegralPencil.leftRebase,Head4.comb]
  have SL0 : S.l0.map ρ=e1:=by rw [swap];exact L1
  have SR0 : S.r0.map ρ=h:=R0
  have SR1 : S.r1.map ρ=g:=R1
  let d4:=crossDen (readPair S.l0 S.r0) (readPair S.l0 S.r1)
  let n4:=crossNum x (readPair S.l0 S.r0) (readPair S.l0 S.r1)
  obtain ⟨D4,N4⟩:=zero_A_front_cross (ρ t) (ρ W) (ρ R) fit root rfit
  have d40 : 3*ρ d4= -75264:=by
    unfold d4
    rw [map_crossDen,map_readPair,map_readPair,SL0,SR0,SR1]
    exact D4
  have n40 : ρ n4=2*ρ d4:=by
    unfold n4 d4
    rw [map_crossNum,map_crossDen,map_readPair,map_readPair,small,SL0,SR0,SR1]
    exact N4
  have d4Live : ρ d4≠0:=by
    intro gone
    rw [gone,mul_zero] at d40
    exact zero_exception_constant_ne hp _ 1030 (-75191) (by norm_num) d40.symm
  obtain ⟨A4,z4,r4⟩:=integral_quotient_of_fit T d4 n4 ((x:K)*c4) S.scaled_clocks.1 d4Live
  have a4 : ρ A4=2:=by rw [r4];exact (div_eq_iff d4Live).2 n40
  exact ⟨A4,A5,z4,z5,a4,a5⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
