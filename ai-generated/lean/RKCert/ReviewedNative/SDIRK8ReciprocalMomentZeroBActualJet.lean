module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroExceptionalTransport
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroBJet
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section

/-! Actual B-factor jets. All coefficient fits and the simple
derivative belong to the same literal normalized Segre polynomial.
The scalar Newton correction never requires an exact quadratic root
in the valued field. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Polynomial Head4 PrincipalPower

variable {K : Type*} [Field K]

theorem zero_B_actual_jets (T : ValuationSubring K) (x a b V W t Q J : T)
    (alpha : K) (D : LiftedChart T x a b (1-alpha))
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (na : IsLocalRing.residue T a≠0) (center : IsLocalRing.residue T V=0)
    (hp : (1031:IsLocalRing.ResidueField T)=0)
    (wval : (W:K)=zeroW (x:K) (V:K)) (tval : (t:K)=zeroT (x:K) (V:K))
    (qval : (Q:K)=zeroQ (x:K) (V:K)) (jval : (J:K)=zeroK (V:K))
    (h : D.h=zeroHead t Q) (rh : D.rh=zeroRhat Q) (rz : D.rz=zeroRz x J)
    (B : 5*(IsLocalRing.residue T W*(IsLocalRing.residue T W+1))+1=0) :
    Near x 2 D.cofs.k0 (-x*D.cofs.k1) ∧
    300*IsLocalRing.residue T D.cofs.k3=5*(3*(2*IsLocalRing.residue T W+1)-2)*IsLocalRing.residue T D.cofs.k1 := by
  let ρ:=IsLocalRing.residue T
  obtain ⟨ct,cq,vfit,tf,qf,F⟩:=zero_actual_scalar_fits T x V W t Q J nx center hp wval tval qval jval
  have root : (zeroPoly x a b ct cq J).eval W=0:=by
    rw [zeroPoly_eval,←tf,←qf,←h,←rh,←rz]
    exact D.segre_zero nx
  have principal:=zero_B_principal_root T x a b V W ct cq J F vfit na hp root B
  have guard:=(zero_B_factor_guards (ρ W) hp B).1
  have live : ρ (5:T)*(2*ρ W+1)≠0:=by simpa only [map_ofNat] using guard
  obtain ⟨w0,c,wfit,wρ,nq⟩:=zero_quadratic_approximation T x W 5 small live principal
  have nd : ρ (20:T)≠0:=by
    rw [map_ofNat]
    exact zero_exception_constant_ne hp _ 464 9 (by norm_num)
  have n4 : ρ (4:T)≠0:=by
    rw [map_ofNat]
    exact zero_exception_constant_ne hp _ 258 1 (by norm_num)
  have nk : ρ (300:T)≠0:=by
    rw [map_ofNat]
    exact zero_exception_constant_ne hp _ 787 229 (by norm_num)
  let num : T:=3-10*(2*w0+1)
  let d:=unitQuotient T num 20 nd
  have df : 20*d=num:=by
    apply Subtype.ext
    change (20:K)*(d:K)=(num:K)
    rw [show (d:K)=(num:K)/(20:K) from coe_unitQuotient T _ _ nd,mul_comm (20:K)]
    exact div_mul_cancel₀ _ (coe_ne_zero_of_residue_ne T (20:T) nd)
  let star:=w0+x*d
  have sx : ρ x=0 := small
  have w0ρ : ρ w0=ρ W := wρ
  have starρ : ρ star=ρ W:=by simp [star,sx,w0ρ]
  obtain ⟨ht,hq⟩:=zero_scalar_at_zero (ρ V) (ρ ct) (ρ cq) (ρ J) (F.map ρ) center
  have deriv:=zero_B_poly_derivative_ne ρ x a b ct cq J small ht hq na hp (ρ W) B
  let f:=jetMap x 2
  have nil : (f x)^2=0:=jet_power_zero x 2
  have quadRoot : 5*(f w0*(f w0+1))+1=0:=by
    have eq:=(near_iff_jet x 2 _ _).1 nq
    simpa only [map_mul,map_add,map_ofNat,map_one,map_zero] using eq
  have dFit : 20*f d=3-10*(2*f w0+1):=by
    simpa only [num,map_mul,map_ofNat,map_add,map_one,map_sub] using congrArg f df
  have u4 : IsUnit (4:JetRing x 2):=by
    simpa only [map_ofNat] using (residue_ne_isUnit T (4:T) n4).map f
  have ud : IsUnit (20:JetRing x 2):=by
    simpa only [map_ofNat] using (residue_ne_isUnit T (20:T) nd).map f
  have uk : IsUnit (300:JetRing x 2):=by
    simpa only [map_ofNat] using (residue_ne_isUnit T (300:T) nk).map f
  obtain ⟨ctfit,cqfit,jfit⟩:=zero_scalar_jet_fit (f x) (f w0+f x*f d) (f V) (f ct) (f cq) (f J)
    nil (zero_jet_candidate_v T x V W w0 c d vfit wfit) (F.map f)
  have fstar : f star=f w0+f x*f d:=by simp [star]
  have ca:=zero_B_candidate_cofactors (f x) (f a) (f b) (f ct) (f cq) (f J) (f w0) (f d)
    nil quadRoot dFit ctfit cqfit jfit u4 ud uk
  have van : segre (cofactors (zeroJetCols (f x) (f a) (f b) (f ct) (f cq) (f J) (f star)))=0:=by
    rw [fstar]
    exact ca.2.2
  have der : ((zeroPoly x a b ct cq J).map ρ).derivative.eval (ρ star)≠0:=by rw [starρ];exact deriv
  obtain ⟨_near,qm0⟩:=zero_candidate_jet_transport T x a b ct cq J W star starρ.symm der root van
  have qm : D.cofs.map f=cofactors (zeroJetCols (f x) (f a) (f b) (f ct) (f cq) (f J) (f w0+f x*f d)):=by
    rw [←fstar,←qm0]
    unfold LiftedChart.cofs LiftedChart.cols zeroJetCols
    rw [h,rh,rz,tf,qf]
  dsimp only at ca
  rw [←qm] at ca
  have n0 : Near x 2 D.cofs.k0 (-x*D.cofs.k1):=by
    apply (near_iff_jet x 2 _ _).2
    simpa only [FourScalars.map,map_mul,map_neg] using ca.1
  have n3 : Near x 2 (300*D.cofs.k3)
      ((5*(3*(2*w0+1)-2)+x*(11-25*(2*w0+1)))*D.cofs.k1):=by
    apply (near_iff_jet x 2 _ _).2
    simpa only [FourScalars.map,map_mul,map_add,map_ofNat,map_one,map_sub] using ca.2.1
  have q3:=residue_of_principal_near ρ x 2 _ _ small (by decide) n3
  simp only [map_mul,map_add,map_ofNat,map_one,map_sub,sx,zero_mul,add_zero,w0ρ] at q3
  exact ⟨n0,q3⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
