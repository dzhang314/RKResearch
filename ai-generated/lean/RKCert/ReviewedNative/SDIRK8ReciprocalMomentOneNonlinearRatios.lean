module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOneLift
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOneNonlinearResidue
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentFirstRatioPencil
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Pay the exact one-chart right complement from its stable cofactor
ratio. This denominator is shared by the linear and nonlinear roots.
The nonlinear first cofactor then pays both integral ratios. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {K : Type*} [Field K]

theorem one_lifted_residue_heads (T : ValuationSubring K) (x a b W Q t C : T)
    (alpha : K) (D : LiftedChart T x a b (1-alpha))
    (small : IsLocalRing.residue T x=0) (relation : Q=W^2*t) (tp : t=x^3*C)
    (h : D.h=oneHead W Q) (rh : D.rh=oneRhat Q) (rz : D.rz=oneRz W Q t) :
    IsLocalRing.residue T Q=0 ∧
    D.h.map (IsLocalRing.residue T)=⟨IsLocalRing.residue T W,1,0,0⟩ ∧
    D.rh.map (IsLocalRing.residue T)=e2 ∧ D.rz.map (IsLocalRing.residue T)=⟨-1,0,0,0⟩ := by
  let ρ:=IsLocalRing.residue T
  have xs : ρ x=0:=small
  have t0 : ρ t=0:=by rw [tp,map_mul,map_pow,xs]; simp
  have q0 : ρ Q=0:=by simp [relation,t0]
  refine ⟨q0,?_,?_,?_⟩
  · rw [h]
    apply Head4.eq_fields
    · rfl
    · exact map_one ρ
    · exact q0
    · exact map_zero ρ
  · rw [rh]
    apply Head4.eq_fields
    · exact map_zero ρ
    · exact map_zero ρ
    · exact map_one ρ
    · change ρ (2*Q)=0; rw [map_mul,q0,mul_zero]
  · rw [rz]
    apply Head4.eq_fields
    · change ρ (-1) = -1; rw [map_neg,map_one]
    · exact map_zero ρ
    · exact map_zero ρ
    · change ρ (-t*(1-2*W*Q))=0; rw [map_mul,map_neg,t0,neg_zero,zero_mul]

theorem one_integral_eta (T : ValuationSubring K) (x W Q R : T) (delta : K)
    (ratio : oneLam (x:K) (W:K) (Q:K) delta*(R:K)=oneNu (W:K) delta)
    (small : IsLocalRing.residue T x=0) (q0 : IsLocalRing.residue T Q=0)
    (live : (IsLocalRing.residue T W)^2-IsLocalRing.residue T R≠0) :
    ∃ Eta : T, (Eta:K)=1-delta ∧
      IsLocalRing.residue T Eta*((IsLocalRing.residue T W)^2-IsLocalRing.residue T R)=
        IsLocalRing.residue T R := by
  let ρ:=IsLocalRing.residue T
  let den:=W^2-R*(1-W*Q)
  let num:=R*oneDen x W
  have fit : (1-delta)*(den:K)=(num:K):=by
    change (oneDen (x:K) (W:K)+(1-delta)*(1-(W:K)*(Q:K)))*(R:K)=
      (1-delta)*(W:K)^2 at ratio
    change (1-delta)*((W:K)^2-(R:K)*(1-(W:K)*(Q:K)))=(R:K)*oneDen (x:K) (W:K)
    linear_combination -ratio
  have qs : ρ Q=0:=q0
  have xs : ρ x=0:=small
  have d0 : ρ den=(ρ W)^2-ρ R:=by simp [den,qs]
  have n0 : ρ num=ρ R:=by simp [num,oneDen,xs]
  have dLive : ρ den≠0:=by rw [d0];exact live
  obtain ⟨Eta,value,res⟩:=integral_quotient_of_fit T den num (1-delta) fit dLive
  refine ⟨Eta,value,?_⟩
  rw [res,n0,d0]
  exact div_mul_cancel₀ _ live

theorem one_nonlinear_integral_ratios (T : ValuationSubring K) (x a b W Q : T)
    (alpha delta : K) (D : LiftedChart T x a b (1-alpha))
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (na : IsLocalRing.residue T a≠0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (q0 : IsLocalRing.residue T Q=0)
    (root : (8*IsLocalRing.residue T W+4)^2=5)
    (h0 : D.h.map (IsLocalRing.residue T)=⟨IsLocalRing.residue T W,1,0,0⟩)
    (rh0 : D.rh.map (IsLocalRing.residue T)=e2)
    (rz0 : D.rz.map (IsLocalRing.residue T)=⟨-1,0,0,0⟩)
    (lam : D.lam=oneLam (x:K) (W:K) (Q:K) delta) (nu : D.nu=oneNu (W:K) delta) :
    ∃ L R Eta : T, (x:K)*(L:K)=1-alpha ∧ D.lam*(R:K)=D.nu ∧ D.lam≠0 ∧ (Eta:K)=1-delta ∧
      2*(8*IsLocalRing.residue T W+4)*IsLocalRing.residue T L=
        IsLocalRing.residue T a*(1-(8*IsLocalRing.residue T W+4)) ∧
      16*IsLocalRing.residue T R=3-(8*IsLocalRing.residue T W+4) ∧
      IsLocalRing.residue T Eta=28+12*(8*IsLocalRing.residue T W+4) := by
  let ρ:=IsLocalRing.residue T
  let C:=cofactors (oneBorderCols (ρ a) (ρ W))
  have notLinear : 2*ρ W+1≠0:=by
    intro z
    apply (one_nonlinear_z_units (ρ W) hp root).1
    linear_combination 4*z
  have xs : ρ x=0:=small
  have H0 : D.h.map ρ=⟨ρ W,1,0,0⟩:=h0
  have RH0 : D.rh.map ρ=e2:=rh0
  have RZ0 : D.rz.map ρ=⟨-1,0,0,0⟩:=rz0
  have cm : D.cofs.map ρ=C:=by
    simp only [C,LiftedChart.cofs,LiftedChart.cols,map_cofactors,map_chartCols,
      xs,H0,RH0,RZ0,chartCols_at_zero,oneBorderCols]
  have c0 : ρ D.cofs.k0=C.k0:=congrArg FourScalars.k0 cm
  have c1 : ρ D.cofs.k1=C.k1:=congrArg FourScalars.k1 cm
  have c2 : ρ D.cofs.k2=C.k2:=congrArg FourScalars.k2 cm
  have cLive : C.k0≠0:=one_nonlinear_first_ne (ρ a) (ρ W) hp na notLinear
  have live : ρ D.cofs.k0≠0:=by rw [c0];exact cLive
  obtain ⟨L,R,lv,rv,nlam,lr,rr⟩:=D.first_residue_cofactor_ratios nx live
  have lf : ρ L*C.k0=C.k1:=by
    rw [c0,c1] at lr
    exact ((div_eq_iff cLive).mp lr.symm).symm
  have rf : ρ R*C.k0=C.k2:=by
    rw [c0,c2] at rr
    exact ((div_eq_iff cLive).mp rr.symm).symm
  obtain ⟨lread,rread⟩:=one_nonlinear_ratio_data (ρ a) (ρ W) (ρ L) (ρ R) hp na lf rf cLive
  have beta : (x:K)*(L:K)=1-alpha:=by rw [lv,mul_comm (x:K),div_mul_cancel₀ _ nx]
  have ratio : D.lam*(R:K)=D.nu:=by rw [rv,mul_comm D.lam,div_mul_cancel₀ _ nlam]
  have decomp := ratio
  rw [lam,nu] at decomp
  obtain ⟨Eta,etaValue,etaFit⟩:=one_integral_eta T x W Q R delta decomp small q0
    (one_nonlinear_eta_den_ne (ρ W) (ρ R) hp root rread)
  exact ⟨L,R,Eta,beta,ratio,nlam,etaValue,lread,rread,one_nonlinear_eta_read (ρ W) (ρ R)
    (ρ Eta) hp root rread etaFit⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
