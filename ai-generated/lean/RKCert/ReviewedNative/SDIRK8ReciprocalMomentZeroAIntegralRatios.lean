module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroExceptionalInverse
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroIntegralPencil
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroAActualJet
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! A-factor fourth-clock data: the inverse left complement is integral
and a unit, the third clock has residue 921, and the last has residue
one. The right ratio only uses the live second cofactor. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open PrincipalPower

variable {K : Type*} [Field K]

theorem zero_A_integral_ratios (T : ValuationSubring K) (x a b W t Q : T)
    (alpha delta : K) (D : LiftedChart T x a b (1-alpha))
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (na : IsLocalRing.residue T a≠0) (a0 : IsLocalRing.residue T a=360)
    (hp : (1031:IsLocalRing.ResidueField T)=0)
    (fit : 2*IsLocalRing.residue T t=(IsLocalRing.residue T W)^2)
    (q0 : IsLocalRing.residue T Q=IsLocalRing.residue T W)
    (root : 3*(IsLocalRing.residue T W*(IsLocalRing.residue T W+1))+1=0)
    (live : IsLocalRing.residue T D.cofs.k1≠0)
    (lam : D.lam=zeroLam (x:K) (Q:K) delta) (nu : D.nu=zeroNu (t:K) (Q:K) delta)
    (n0 : Near x 2 (a*D.cofs.k0) (x*(1-a)*D.cofs.k1))
    (n3 : 720*IsLocalRing.residue T D.cofs.k3=60*(2*IsLocalRing.residue T W+1)*IsLocalRing.residue T D.cofs.k1) :
    ∃ I B R Eta : T, (I:K)*(1-alpha)=1 ∧ (B:K)=1-alpha ∧ IsLocalRing.residue T B=1-921 ∧
      D.lam*(R:K)=D.nu ∧ D.lam≠0 ∧ 12*IsLocalRing.residue T R=2*IsLocalRing.residue T W+1 ∧
      (Eta:K)=1-delta ∧ IsLocalRing.residue T Eta=2 := by
  let ρ:=IsLocalRing.residue T
  have sx : ρ x=0 := small
  let q:=D.cofs
  obtain ⟨d,hd⟩:=n0
  change a*q.k0-x*(1-a)*q.k1=x^2*d at hd
  let ia:=unitReciprocal T a na
  have inv : a*ia=1:=by
    apply Subtype.ext
    exact mul_inv_cancel₀ (coe_ne_zero_of_residue_ne T a na)
  let z:=ia*((1-a)*q.k1+x*d)
  have aq : a*q.k0=x*((1-a)*q.k1+x*d):=by linear_combination hd
  have qfit : q.k0=x*z:=calc
    _=ia*(a*q.k0):=by rw [←mul_assoc,mul_comm ia a,inv,one_mul]
    _=ia*(x*((1-a)*q.k1+x*d)):=by rw [aq]
    _=_:=by unfold z;ring
  have az : a*z=(1-a)*q.k1+x*d:=by unfold z;rw [←mul_assoc,inv,one_mul]
  obtain ⟨I,R,iv,ratio,nlam,iz,rread⟩:=zero_exception_inverse_ratio T x a b z alpha D nx live qfit
  have az0:=congrArg ρ az
  simp only [map_mul,map_add,map_sub,map_one,sx,zero_mul,add_zero] at az0
  have iz0:=congrArg ρ iz
  rw [map_mul] at iz0
  have iread : ρ a*ρ I=1-ρ a:=by
    apply mul_right_cancel₀ live
    linear_combination az0+ρ a*iz0
  have nminus : 1-ρ a≠0:=by
    rw [a0]
    exact zero_exception_constant_ne hp _ 112 (-39) (by norm_num)
  have iLive : ρ I≠0:=by
    intro gone
    rw [gone,mul_zero] at iread
    exact nminus iread.symm
  obtain ⟨B,bv,bx⟩:=zero_beta_from_inverse T I alpha iv iLive
  have bread : ρ B*(1-ρ a)=ρ a:=by linear_combination ρ a*bx-ρ B*iread
  have cand : (1-921)*(1-ρ a)=ρ a:=by
    rw [a0]
    have e : (1-921:IsLocalRing.ResidueField T)*(1-360)=360+1031*320:=by norm_num
    rw [hp,zero_mul,add_zero] at e
    exact e
  have b0 : ρ B=1-921:=mul_right_cancel₀ nminus (bread.trans cand.symm)
  have r720 : 720*ρ R=60*(2*ρ W+1):=by
    apply mul_right_cancel₀ live
    linear_combination n3+720*rread
  have n60 : (60:IsLocalRing.ResidueField T)≠0:=zero_exception_constant_ne hp _ 842 49 (by norm_num)
  have r12 : 12*ρ R=2*ρ W+1:=by
    apply mul_left_cancel₀ n60
    linear_combination r720
  have denLive : ρ t*ρ Q-ρ R≠0:=by
    rw [q0]
    exact (zero_A_right_den (ρ t) (ρ W) (ρ R) hp fit root r12).2
  have decomp:=ratio
  rw [lam,nu] at decomp
  obtain ⟨Eta,etaValue,etaFit⟩:=zero_integral_eta T x t Q R delta decomp small denLive
  rw [q0] at etaFit
  exact ⟨I,B,R,Eta,iv,bv,b0,ratio,nlam,r12,etaValue,zero_A_eta_residue (ρ t) (ρ W) (ρ R) (ρ Eta)
    hp fit root r12 etaFit⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
