module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroExceptionalTransport
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroAHeadJet
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section

/-! Actual A-factor jets. All coefficient fits and the simple
derivative belong to the same literal normalized Segre polynomial.
The scalar Newton correction never requires an exact quadratic root
in the valued field. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Polynomial Head4 PrincipalPower

variable {K : Type*} [Field K]

theorem zero_A_actual_jets (T : ValuationSubring K) (x a b V W t Q J : T)
    (alpha : K) (D : LiftedChart T x a b (1-alpha))
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (na : IsLocalRing.residue T a≠0) (center : IsLocalRing.residue T V=0)
    (hp : (1031:IsLocalRing.ResidueField T)=0)
    (wval : (W:K)=zeroW (x:K) (V:K)) (tval : (t:K)=zeroT (x:K) (V:K))
    (qval : (Q:K)=zeroQ (x:K) (V:K)) (jval : (J:K)=zeroK (V:K))
    (h : D.h=zeroHead t Q) (rh : D.rh=zeroRhat Q) (rz : D.rz=zeroRz x J)
    (A : 3*(IsLocalRing.residue T W*(IsLocalRing.residue T W+1))+1=0) :
    Near x 2 (a*D.cofs.k0) (x*(1-a)*D.cofs.k1) ∧
    720*IsLocalRing.residue T D.cofs.k3=60*(2*IsLocalRing.residue T W+1)*IsLocalRing.residue T D.cofs.k1 ∧
    Near x 2 (D.h.eval 0) (x*2*D.h.eval 1) := by
  let ρ:=IsLocalRing.residue T
  obtain ⟨ct,cq,vfit,tf,qf,F⟩:=zero_actual_scalar_fits T x V W t Q J nx center hp wval tval qval jval
  have root : (zeroPoly x a b ct cq J).eval W=0:=by
    rw [zeroPoly_eval,←tf,←qf,←h,←rh,←rz]
    exact D.segre_zero nx
  have principal:=zero_A_principal_root T x a b V W ct cq J F vfit na hp root A
  have guard:=(zero_A_factor_guards (ρ W) hp A).1
  have live : ρ (3:T)*(2*ρ W+1)≠0:=by simpa only [map_ofNat] using guard
  obtain ⟨w0,c,wfit,wρ,nq⟩:=zero_quadratic_approximation T x W 3 small live principal
  have nd : ρ (3:T)≠0:=by
    rw [map_ofNat]
    exact zero_exception_constant_ne hp _ 344 1 (by norm_num)
  have n4 : ρ (4:T)≠0:=by
    rw [map_ofNat]
    exact zero_exception_constant_ne hp _ 258 1 (by norm_num)
  have nk : ρ (720:T)≠0:=by
    rw [map_ofNat]
    exact zero_exception_constant_ne hp _ 242 169 (by norm_num)
  let num : T:=-2
  let d:=unitQuotient T num 3 nd
  have df : 3*d=num:=by
    apply Subtype.ext
    change (3:K)*(d:K)=(num:K)
    rw [show (d:K)=(num:K)/(3:K) from coe_unitQuotient T _ _ nd,mul_comm (3:K)]
    exact div_mul_cancel₀ _ (coe_ne_zero_of_residue_ne T (3:T) nd)
  let star:=w0+x*d
  have sx : ρ x=0 := small
  have w0ρ : ρ w0=ρ W := wρ
  have starρ : ρ star=ρ W:=by simp [star,sx,w0ρ]
  obtain ⟨ht,hq⟩:=zero_scalar_at_zero (ρ V) (ρ ct) (ρ cq) (ρ J) (F.map ρ) center
  have deriv:=zero_A_poly_derivative_ne ρ x a b ct cq J small ht hq na hp (ρ W) A
  let f:=jetMap x 2
  have nil : (f x)^2=0:=jet_power_zero x 2
  have quadRoot : 3*(f w0*(f w0+1))+1=0:=by
    have eq:=(near_iff_jet x 2 _ _).1 nq
    simpa only [map_mul,map_add,map_ofNat,map_one,map_zero] using eq
  have dFit : 3*f d=-2:=by
    simpa only [num,map_mul,map_ofNat,map_neg] using congrArg f df
  have u4 : IsUnit (4:JetRing x 2):=by
    simpa only [map_ofNat] using (residue_ne_isUnit T (4:T) n4).map f
  have ud : IsUnit (3:JetRing x 2):=by
    simpa only [map_ofNat] using (residue_ne_isUnit T (3:T) nd).map f
  have uk : IsUnit (720:JetRing x 2):=by
    simpa only [map_ofNat] using (residue_ne_isUnit T (720:T) nk).map f
  obtain ⟨ctfit,cqfit,jfit⟩:=zero_scalar_jet_fit (f x) (f w0+f x*f d) (f V) (f ct) (f cq) (f J)
    nil (zero_jet_candidate_v T x V W w0 c d vfit wfit) (F.map f)
  have fstar : f star=f w0+f x*f d:=by simp [star]
  have ca:=zero_A_candidate_cofactors (f x) (f a) (f b) (f ct) (f cq) (f J) (f w0) (f d)
    nil quadRoot dFit ctfit cqfit jfit u4 ud uk ((residue_ne_isUnit T a na).map f)
  have van : segre (cofactors (zeroJetCols (f x) (f a) (f b) (f ct) (f cq) (f J) (f star)))=0:=by
    rw [fstar]
    exact ca.2.2
  have der : ((zeroPoly x a b ct cq J).map ρ).derivative.eval (ρ star)≠0:=by rw [starρ];exact deriv
  obtain ⟨near,qm0⟩:=zero_candidate_jet_transport T x a b ct cq J W star starρ.symm der root van
  have qm : D.cofs.map f=cofactors (zeroJetCols (f x) (f a) (f b) (f ct) (f cq) (f J) (f w0+f x*f d)):=by
    rw [←fstar,←qm0]
    unfold LiftedChart.cofs LiftedChart.cols zeroJetCols
    rw [h,rh,rz,tf,qf]
  dsimp only at ca
  rw [←qm] at ca
  have n0 : Near x 2 (a*D.cofs.k0) (x*(1-a)*D.cofs.k1):=by
    apply (near_iff_jet x 2 _ _).2
    simpa only [FourScalars.map,map_mul,map_sub,map_one] using ca.1
  have n3 : Near x 2 (720*D.cofs.k3)
      ((60*(2*w0+1)+x*(-77+105*(2*w0+1)))*D.cofs.k1):=by
    apply (near_iff_jet x 2 _ _).2
    simpa only [FourScalars.map,map_mul,map_add,map_ofNat,map_one,map_neg] using ca.2.1
  have q3:=residue_of_principal_near ρ x 2 _ _ small (by decide) n3
  simp only [map_mul,map_add,map_ofNat,map_one,map_neg,sx,zero_mul,add_zero,w0ρ] at q3
  have read : f W=f star:=(near_iff_jet x 2 _ _).1 near
  have hh : D.h.map f=zeroHead (f ct*(f w0+f x*f d)^2) (f cq*(f w0+f x*f d)):=by
    rw [h,tf,qf,zero_jet_head_map,read,fstar]
  have H:=zero_A_head_jet (f x) (f ct) (f cq) (f w0) (f d) nil quadRoot dFit ctfit cqfit u4
  dsimp only at H
  rw [←hh] at H
  refine ⟨n0,q3,?_⟩
  apply (near_iff_jet x 2 _ _).2
  simpa only [Head4.map_eval,map_mul,map_ofNat] using H

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
