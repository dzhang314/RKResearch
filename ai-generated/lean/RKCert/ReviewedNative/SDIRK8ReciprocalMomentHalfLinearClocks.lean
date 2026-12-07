module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfLinearRoot
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfLinearNear
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentLiftedChart
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Actual half-linear cofactor jets give a unit quotient for r0/x,
a live r1, and both original fourth-clock limits. No middle clock
integrality or unproved cofactor division is assumed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open PrincipalPower

variable {K : Type*} [Field K]

theorem half_linear_cofactor_data (T : ValuationSubring K)
    (x a b : T) (beta : K) (D : LiftedChart T x a b beta)
    (small : IsLocalRing.residue T x=0)
    (na : IsLocalRing.residue T a≠0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (jet : D.cofs.map (jetMap x 2)=
      cofactors (halfLinearCols (jetMap x 2 x) (jetMap x 2 a) (jetMap x 2 b))) :
    ∃ z : T, D.cofs.k0=x*z ∧
      IsLocalRing.residue T z= -IsLocalRing.residue T D.cofs.k1 ∧
      IsLocalRing.residue T D.cofs.k1≠0 ∧
      20*IsLocalRing.residue T D.cofs.k3=12*IsLocalRing.residue T D.cofs.k1 := by
  let ρ:=IsLocalRing.residue T
  have xs : ρ x=0:=small
  let f:=jetMap x 2
  let q:=D.cofs
  let Q:=cofactors (halfLinearCols x a b)
  have qm : q.map f=Q.map f:=by
    unfold Q
    rw [map_cofactors,halfLinearCols_map]
    exact jet
  have n1 : Near x 2 q.k1 Q.k1:=(near_iff_jet x 2 _ _).2 (congrArg FourScalars.k1 qm)
  have r1:=residue_of_principal_near ρ x 2 q.k1 Q.k1 small (by decide) n1
  have read : ρ Q.k1=(cofactors (halfLinearCols 0 (ρ a) (ρ b))).k1:=by
    have e:=congrArg FourScalars.k1 (map_cofactors ρ (halfLinearCols x a b))
    rw [halfLinearCols_map,small] at e
    exact e
  have live : ρ q.k1≠0:=by
    rw [r1,read]
    exact half_linear_border_second_ne (ρ a) (ρ b) na hp
  have u20:=residue_ne_isUnit T (20:T) (by simpa [ρ,map_ofNat] using half_residue_twenty_ne hp)
  have u : IsUnit (20:JetRing x 2):=by simpa only [map_ofNat] using u20.map f
  have e:=half_linear_candidate_cofactors (f x) (f a) (f b) (jet_power_zero x 2) u
  dsimp only at e
  rw [←jet] at e
  have n0 : Near x 2 q.k0 (-x*q.k1):=by
    apply (near_iff_jet x 2 _ _).2
    simpa only [FourScalars.map,map_neg,map_mul] using e.1
  have n3 : Near x 2 (20*q.k3) ((12-21*x)*q.k1):=by
    apply (near_iff_jet x 2 _ _).2
    simpa only [FourScalars.map,map_sub,map_mul,map_ofNat] using e.2.2.1
  have r3:=residue_of_principal_near ρ x 2 _ _ small (by decide) n3
  obtain ⟨k,hk⟩:=n0
  let z:=-q.k1+x*k
  have q0 : q.k0=x*z:=by
    unfold z
    linear_combination hk
  have z0 : ρ z= -(ρ q.k1):=by simp [z,xs]
  refine ⟨z,q0,z0,live,?_⟩
  simpa [xs,map_ofNat] using r3

/-- The left physical fourth-clock complement beta is an integral
unit of residue −1. The right complement is exactly x² times an
integral ratio of residue 3/5. -/
theorem half_linear_fourth_clocks (T : ValuationSubring K)
    (x a b : T) (alpha delta : K) (D : LiftedChart T x a b (1-alpha))
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (na : IsLocalRing.residue T a≠0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (lam : D.lam=(x:K)^2) (nu : D.nu=1-delta)
    (jet : D.cofs.map (jetMap x 2)=
      cofactors (halfLinearCols (jetMap x 2 x) (jetMap x 2 a) (jetMap x 2 b))) :
    ∃ B R : T, (B:K)=1-alpha ∧ IsLocalRing.residue T B= -1 ∧ IsUnit B ∧
      (x:K)^2*(R:K)=1-delta ∧ 5*IsLocalRing.residue T R=3 := by
  let ρ:=IsLocalRing.residue T
  have xs : ρ x=0:=small
  let q:=D.cofs
  obtain ⟨z,q0,z0,live,q3⟩:=half_linear_cofactor_data T x a b (1-alpha) D small na hp jet
  obtain ⟨R,rv,_nl,_nb,_n0,cross,rR⟩:=D.second_residue_cofactor_ratios nx live
  have q0K : (q.k0:K)=(x:K)*(z:K):=congrArg Subtype.val q0
  rw [q0K] at cross
  have beta_eq : (1-alpha)*(z:K)=(q.k1:K):=by
    apply mul_left_cancel₀ nx
    linear_combination cross
  have zn : ρ z≠0:=by rw [z0];exact neg_ne_zero.mpr live
  let B:=unitQuotient T q.k1 z zn
  have bv : (B:K)=1-alpha:=by
    calc
      _=(q.k1:K)/(z:K):=coe_unitQuotient T q.k1 z zn
      _=_:=(div_eq_iff (coe_ne_zero_of_residue_ne T z zn)).2 beta_eq.symm
  have b0 : ρ B= -1:=by
    rw [show ρ B=ρ q.k1/ρ z from residue_unitQuotient T q.k1 z zn,z0]
    apply (div_eq_iff (neg_ne_zero.mpr live)).2
    ring
  have bu : IsUnit B:=residue_ne_isUnit T B (by rw [b0];exact neg_ne_zero.mpr one_ne_zero)
  have eta : (x:K)^2*(R:K)=1-delta:=by
    rw [rv,lam,nu,mul_comm ((x:K)^2),div_mul_cancel₀ _ (pow_ne_zero 2 nx)]
  have r20 : 20*ρ R=12:=by
    apply mul_right_cancel₀ live
    rw [mul_assoc,rR,div_mul_cancel₀ _ live]
    exact q3
  have four : (4:IsLocalRing.ResidueField T)≠0:=by
    simpa only [show (2:IsLocalRing.ResidueField T)^2=4 by norm_num] using
      pow_ne_zero 2 (residue_two_ne hp)
  have r5 : 5*ρ R=3:=by
    apply mul_left_cancel₀ four
    linear_combination r20
  exact ⟨B,R,bv,b0,bu,eta,r5⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
