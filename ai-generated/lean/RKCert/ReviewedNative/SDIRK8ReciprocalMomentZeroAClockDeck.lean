module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroAMiddle
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroAIntegralRatios
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The A quadratic pays the complete ordinary clock deck and the
actual divided signed-head mass. Only the original ordinary minor
vanishing stays to be used; there are no remaining chart guards. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open PrincipalPower Head4

variable {K : Type*} [Field K] [CharZero K]

theorem zero_A_clock_deck (T : ValuationSubring K) (x a b V W t Q J : T)
    (c4 c5 edge alpha delta : K) (D : LiftedChart T x a b (1-alpha))
    (family : RealizedRearFamily (x:K) (a:K) (b:K) c4 c5 edge alpha delta (V:K))
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (na : IsLocalRing.residue T a≠0) (a0 : IsLocalRing.residue T a=360)
    (hp : (1031:IsLocalRing.ResidueField T)=0) (center : IsLocalRing.residue T V=0)
    (wval : (W:K)=zeroW (x:K) (V:K)) (tval : (t:K)=zeroT (x:K) (V:K))
    (qval : (Q:K)=zeroQ (x:K) (V:K)) (jval : (J:K)=zeroK (V:K))
    (relation : 2*t-Q^2=x*J*Q*t) (q0 : IsLocalRing.residue T Q=IsLocalRing.residue T W)
    (h : D.h=zeroHead t Q) (rh : D.rh=zeroRhat Q) (rz : D.rz=zeroRz x J)
    (lam : D.lam=zeroLam (x:K) (Q:K) delta) (nu : D.nu=zeroNu (t:K) (Q:K) delta)
    (root : 3*(IsLocalRing.residue T W*(IsLocalRing.residue T W+1))+1=0) :
    ∃ A3 A4 A5 A6 H : T,
      (A3:K)=alpha ∧ (A4:K)=(x:K)*c4 ∧ (A5:K)=(x:K)*c5 ∧ (A6:K)=(x:K)-delta ∧
      IsLocalRing.residue T A3=921 ∧ IsLocalRing.residue T A4=2 ∧ IsLocalRing.residue T A5=1 ∧
      IsLocalRing.residue T A6=1 ∧ D.h.eval 0=x*H ∧
      IsLocalRing.residue T H=2*(D.h.map (IsLocalRing.residue T)).eval 1 ∧
      (D.h.map (IsLocalRing.residue T)).eval 1≠0 := by
  let ρ:=IsLocalRing.residue T
  obtain ⟨fit,h0,rh0,rz0⟩:=zero_lifted_residue_heads T x a b W t Q J alpha D small relation q0 h rh rz
  obtain ⟨n0,n3,near⟩:=zero_A_actual_jets T x a b V W t Q J alpha D nx small na center hp
    wval tval qval jval h rh rz root
  have live:=zero_exception_actual_second_ne T x a b W t alpha D small na hp fit (Or.inl root) h0 rh0 rz0
  obtain ⟨I,B,R,Eta,iv,bv,b0,ratio,nlam,rfit,etaValue,eta0⟩:=zero_A_integral_ratios T x a b W t Q alpha delta D
    nx small na a0 hp fit q0 root live lam nu n0 n3
  obtain ⟨P,_l0,_l1,L0,L1,R0,R1⟩:=zero_exception_pencil T x a b V W t Q J I R c4 c5 edge alpha delta D family
    nx small center hp tval qval relation h rh rz lam nu iv ratio nlam h0 rh0 rz0
  obtain ⟨A4,A5,z4,z5,r4,r5⟩:=zero_A_middle_clocks T x W t R c4 c5 edge P small hp fit root rfit L0 L1 R0 R1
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
  have bbar : ρ B=1-921 := b0
  have etabar : ρ Eta=2 := eta0
  have r3 : ρ A3=921:=by simp only [A3,map_sub,map_one,bbar];ring
  have r6 : ρ A6=1:=by simp only [A6,map_add,map_sub,map_one,sx,etabar];ring
  obtain ⟨s,hs⟩:=near
  change D.h.eval 0-x*2*D.h.eval 1=x^2*s at hs
  let H:=2*D.h.eval 1+x*s
  have Hfit : D.h.eval 0=x*H:=by unfold H;linear_combination hs
  have H0 : ρ H=2*(D.h.map ρ).eval 1:=by
    simp only [H,map_add,map_mul,map_ofNat,sx,zero_mul,add_zero,Head4.map_eval]
  have mass : (D.h.map ρ).eval 1≠0:=by
    rw [h0]
    exact zero_A_next_mass_ne (ρ t) (ρ W) hp fit root
  exact ⟨A3,A4,A5,A6,H,z3,z4,z5,z6,r3,r4,r5,r6,Hfit,H0,mass⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
