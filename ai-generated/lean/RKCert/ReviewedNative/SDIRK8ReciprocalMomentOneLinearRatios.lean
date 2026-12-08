module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOneLinearRoot
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOneNonlinearRatios
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! One-linear first-order cofactor data pay the actual left complement
as an integral unit and the right complement with residue two. All
division follows the live second cofactor and the principal-power fit. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open PrincipalPower Head4

private theorem value_live {R : Type*} [Field R] (hp : (1031:R)=0)
    (n k q : R) (e : n*k=1+1031*q) : n≠0 := by
  intro z
  rw [z,zero_mul,hp,zero_mul,add_zero] at e
  exact zero_ne_one e

theorem one_linear_second_ne {R : Type*} [Field R] (a w : R)
    (hp : (1031:R)=0) (na : a≠0) (linear : 2*w+1=0) :
    (cofactors (oneBorderCols a w)).k1≠0 := by
  have e:=(one_border_cofactor_reads a w).2.1
  have w8 : 8*w+3= -1:=by linear_combination 4*linear
  rw [w8] at e
  have r : 8*(cofactors (oneBorderCols a w)).k1=1381360067999170560000*a^2:=by
    linear_combination e
  intro z
  rw [z,mul_zero] at r
  exact mul_ne_zero (one_nonlinear_constants hp).1 (pow_ne_zero 2 na) r.symm

theorem one_linear_eta_den_identity {R : Type*} [CommRing R] (w r : R)
    (linear : 2*w+1=0) (fit : 6*r=1) : 12*(w^2-r)=1 := by
  linear_combination 3*(2*w-1)*linear-2*fit

theorem one_linear_eta_read {R : Type*} [CommRing R] (w r eta : R)
    (linear : 2*w+1=0) (fit : 6*r=1) (etaFit : eta*(w^2-r)=r) : eta=2 := by
  have den:=one_linear_eta_den_identity w r linear fit
  linear_combination 12*etaFit-eta*den+2*fit

variable {K : Type*} [Field K]

theorem one_linear_integral_ratios (T : ValuationSubring K) (x a b W Q : T)
    (alpha delta : K) (D : LiftedChart T x a b (1-alpha))
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (na : IsLocalRing.residue T a≠0) (a0 : IsLocalRing.residue T a=360)
    (hp : (1031:IsLocalRing.ResidueField T)=0)
    (qzero : IsLocalRing.residue T Q=0) (linear : 2*IsLocalRing.residue T W+1=0)
    (h0 : D.h.map (IsLocalRing.residue T)=⟨IsLocalRing.residue T W,1,0,0⟩)
    (rh0 : D.rh.map (IsLocalRing.residue T)=e2)
    (rz0 : D.rz.map (IsLocalRing.residue T)=⟨-1,0,0,0⟩)
    (lam : D.lam=oneLam (x:K) (W:K) (Q:K) delta) (nu : D.nu=oneNu (W:K) delta)
    (n0 : Near x 2 (a*D.cofs.k0) (x*(1-a)*D.cofs.k1))
    (n3 : Near x 2 (24*D.cofs.k3) ((4+x)*D.cofs.k1)) :
    ∃ B R Eta : T, (B:K)=1-alpha ∧ IsLocalRing.residue T B=1-921 ∧ IsLocalRing.residue T B≠0 ∧
      D.lam*(R:K)=D.nu ∧ D.lam≠0 ∧ 6*IsLocalRing.residue T R=1 ∧
      (Eta:K)=1-delta ∧ IsLocalRing.residue T Eta=2 := by
  let ρ:=IsLocalRing.residue T
  have sx : ρ x=0:=small
  have H0 : D.h.map ρ=⟨ρ W,1,0,0⟩:=h0
  have RH0 : D.rh.map ρ=e2:=rh0
  have RZ0 : D.rz.map ρ=⟨-1,0,0,0⟩:=rz0
  let q:=D.cofs
  have cm : q.map ρ=cofactors (oneBorderCols (ρ a) (ρ W)):=by
    simp only [q,LiftedChart.cofs,LiftedChart.cols,map_cofactors,map_chartCols,
      sx,H0,RH0,RZ0,chartCols_at_zero,oneBorderCols]
  have c1 : ρ q.k1=(cofactors (oneBorderCols (ρ a) (ρ W))).k1:=congrArg FourScalars.k1 cm
  have live : ρ q.k1≠0:=by
    rw [c1]
    exact one_linear_second_ne (ρ a) (ρ W) hp na linear
  obtain ⟨d,hd⟩:=n0
  change a*q.k0-x*(1-a)*q.k1=x^2*d at hd
  let I:=unitReciprocal T a na
  have ai : a*I=1:=by
    apply Subtype.ext
    exact mul_inv_cancel₀ (coe_ne_zero_of_residue_ne T a na)
  let z:=I*((1-a)*q.k1+x*d)
  have aq : a*q.k0=x*((1-a)*q.k1+x*d):=by linear_combination hd
  have q0 : q.k0=x*z:=calc
    _=I*(a*q.k0):=by rw [←mul_assoc,mul_comm I a,ai,one_mul]
    _=I*(x*((1-a)*q.k1+x*d)):=by rw [aq]
    _=_:=by unfold z;ring
  have az : a*z=(1-a)*q.k1+x*d:=by unfold z;rw [←mul_assoc,ai,one_mul]
  have az0 := congrArg ρ az
  simp only [map_mul,map_add,map_sub,map_one,sx,zero_mul,add_zero] at az0
  have nminus : 1-ρ a≠0:=by
    rw [a0]
    exact value_live hp _ 112 (-39) (by norm_num)
  have zLive : ρ z≠0:=by
    intro zz
    rw [zz,mul_zero] at az0
    exact mul_ne_zero nminus live az0.symm
  obtain ⟨R,rv,nlam,_nb,_nq0,cross,rR⟩:=D.second_residue_cofactor_ratios nx live
  have q0K : (q.k0:K)=(x:K)*(z:K):=congrArg Subtype.val q0
  change (1-alpha)*(q.k0:K)=(x:K)*(q.k1:K) at cross
  rw [q0K] at cross
  have bFit : (1-alpha)*(z:K)=(q.k1:K):=by
    apply mul_left_cancel₀ nx
    linear_combination cross
  let B:=unitQuotient T q.k1 z zLive
  have bValue : (B:K)=1-alpha:=by
    rw [show (B:K)=(q.k1:K)/(z:K) from coe_unitQuotient T q.k1 z zLive]
    exact (div_eq_iff (coe_ne_zero_of_residue_ne T z zLive)).2 bFit.symm
  have b0fit : ρ B*ρ z=ρ q.k1:=by
    rw [show ρ B=ρ q.k1/ρ z from residue_unitQuotient T q.k1 z zLive]
    exact div_mul_cancel₀ _ zLive
  have bRel : ρ B*(1-ρ a)=ρ a:=by
    apply mul_right_cancel₀ live
    linear_combination (ρ a)*b0fit-(ρ B)*az0
  have bCand : (1-921)*(1-ρ a)=ρ a:=by
    rw [a0]
    have e : (1-921:IsLocalRing.ResidueField T)*(1-360)=360+1031*320:=by norm_num
    rw [hp,zero_mul,add_zero] at e
    exact e
  have b0 : ρ B=1-921:=mul_right_cancel₀ nminus (bRel.trans bCand.symm)
  have bLive : ρ B≠0:=by
    intro bb
    rw [bb,zero_mul] at bRel
    exact na bRel.symm
  have q3 := residue_of_principal_near ρ x 2 _ _ small (by decide) n3
  simp only [map_mul,map_add,map_ofNat,sx,add_zero] at q3
  have r24 : 24*ρ R=4:=by
    apply mul_right_cancel₀ live
    rw [mul_assoc,rR,div_mul_cancel₀ _ live]
    exact q3
  have four : (4:IsLocalRing.ResidueField T)≠0:=value_live hp _ 258 1 (by norm_num)
  have r6 : 6*ρ R=1:=by
    apply mul_left_cancel₀ four
    linear_combination r24
  have ratio : D.lam*(R:K)=D.nu:=by rw [rv,mul_comm D.lam,div_mul_cancel₀ _ nlam]
  have decomp:=ratio
  rw [lam,nu] at decomp
  have denLive : (ρ W)^2-ρ R≠0:=by
    have e:=one_linear_eta_den_identity (ρ W) (ρ R) linear r6
    intro z
    rw [z,mul_zero] at e
    exact zero_ne_one e
  obtain ⟨Eta,etaValue,etaFit⟩:=one_integral_eta T x W Q R delta decomp small qzero denLive
  exact ⟨B,R,Eta,bValue,b0,bLive,ratio,nlam,r6,etaValue,
    one_linear_eta_read (ρ W) (ρ R) (ρ Eta) linear r6 etaFit⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
