module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroExceptionalInverse
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroIntegralPencil
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroBActualJet
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! B-factor fourth-clock and inverse-left data. The crucial exact
I+1=x*c supplies the same rank-one middle cancellation as the
half-linear chart. Both right-complement guards are earned. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open PrincipalPower

variable {K : Type*} [Field K]

theorem zero_B_integral_ratios (T : ValuationSubring K) (x a b W t Q : T)
    (alpha delta : K) (D : LiftedChart T x a b (1-alpha))
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (hp : (1031:IsLocalRing.ResidueField T)=0)
    (fit : 2*IsLocalRing.residue T t=(IsLocalRing.residue T W)^2)
    (q0 : IsLocalRing.residue T Q=IsLocalRing.residue T W)
    (root : 5*(IsLocalRing.residue T W*(IsLocalRing.residue T W+1))+1=0)
    (live : IsLocalRing.residue T D.cofs.k1≠0)
    (lam : D.lam=zeroLam (x:K) (Q:K) delta) (nu : D.nu=zeroNu (t:K) (Q:K) delta)
    (n0 : Near x 2 D.cofs.k0 (-x*D.cofs.k1))
    (n3 : 300*IsLocalRing.residue T D.cofs.k3=5*(3*(2*IsLocalRing.residue T W+1)-2)*IsLocalRing.residue T D.cofs.k1) :
    ∃ I c B R Eta : T, (I:K)*(1-alpha)=1 ∧ I+1=x*c ∧ (B:K)=1-alpha ∧ IsLocalRing.residue T B= -1 ∧
      D.lam*(R:K)=D.nu ∧ D.lam≠0 ∧ 60*IsLocalRing.residue T R=3*(2*IsLocalRing.residue T W+1)-2 ∧
      (Eta:K)=1-delta ∧ IsLocalRing.residue T Eta= -26-60*(2*IsLocalRing.residue T W+1) := by
  let ρ:=IsLocalRing.residue T
  have sx : ρ x=0 := small
  let q:=D.cofs
  obtain ⟨d,hd⟩:=n0
  change q.k0-(-x*q.k1)=x^2*d at hd
  let z:= -q.k1+x*d
  have qfit : q.k0=x*z:=by unfold z;linear_combination hd
  obtain ⟨I,R,iv,ratio,nlam,iz,rread⟩:=zero_exception_inverse_ratio T x a b z alpha D nx live qfit
  let c:=unitQuotient T d q.k1 live
  have ck : c*q.k1=d:=by
    apply Subtype.ext
    change (c:K)*(q.k1:K)=(d:K)
    rw [show (c:K)=(d:K)/(q.k1:K) from coe_unitQuotient T d q.k1 live,
      div_mul_cancel₀ _ (coe_ne_zero_of_residue_ne T q.k1 live)]
  have q1nz : q.k1≠0:=by
    intro gone
    exact live (by rw [gone,map_zero])
  have corr : I+1=x*c:=by
    apply mul_right_cancel₀ q1nz
    change I*q.k1= -q.k1+x*d at iz
    linear_combination iz-x*ck
  have i0 : ρ I= -1:=by
    have e:=congrArg ρ corr
    simp only [map_add,map_one,map_mul,sx,zero_mul] at e
    linear_combination e
  have iLive : ρ I≠0:=by rw [i0];exact neg_ne_zero.mpr one_ne_zero
  obtain ⟨B,bv,bx⟩:=zero_beta_from_inverse T I alpha iv iLive
  have b0 : ρ B= -1:=by rw [i0] at bx;linear_combination -bx
  have r300 : 300*ρ R=5*(3*(2*ρ W+1)-2):=by
    apply mul_right_cancel₀ live
    linear_combination n3+300*rread
  have n5 : (5:IsLocalRing.ResidueField T)≠0:=zero_exception_constant_ne hp _ 825 4 (by norm_num)
  have r60 : 60*ρ R=3*(2*ρ W+1)-2:=by
    apply mul_left_cancel₀ n5
    linear_combination r300
  have denLive : ρ t*ρ Q-ρ R≠0:=by
    rw [q0]
    exact (zero_B_right_den (ρ t) (ρ W) (ρ R) fit root r60).2
  have decomp:=ratio
  rw [lam,nu] at decomp
  obtain ⟨Eta,etaValue,etaFit⟩:=zero_integral_eta T x t Q R delta decomp small denLive
  rw [q0] at etaFit
  exact ⟨I,c,B,R,Eta,iv,corr,bv,b0,ratio,nlam,r60,etaValue,zero_B_eta_residue (ρ t) (ρ W) (ρ R) (ρ Eta)
    fit root r60 etaFit⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
