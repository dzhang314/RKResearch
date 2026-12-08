module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroIntegralPencil
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroGenericRatiosRead

@[expose] public section

/-! On the generic zero factor the first residue cofactor is live,
so the exact original fourth-clock complements and two integral
cofactor ratios are obtained without any jet. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4 ZeroGuards

variable {K : Type*} [Field K]

theorem zero_generic_integral_ratios (T : ValuationSubring K) (x a b W t Q : T)
    (alpha delta : K) (D : LiftedChart T x a b (1-alpha))
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (na : IsLocalRing.residue T a≠0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (fit : 2*IsLocalRing.residue T t=(IsLocalRing.residue T W)^2)
    (q0 : IsLocalRing.residue T Q=IsLocalRing.residue T W)
    (root : genericG (IsLocalRing.residue T W*(IsLocalRing.residue T W+1))=0)
    (h0 : D.h.map (IsLocalRing.residue T)=⟨IsLocalRing.residue T t,IsLocalRing.residue T W,1,0⟩)
    (rh0 : D.rh.map (IsLocalRing.residue T)=⟨0,0,IsLocalRing.residue T W,2⟩)
    (rz0 : D.rz.map (IsLocalRing.residue T)=⟨-1,0,0,0⟩)
    (lam : D.lam=zeroLam (x:K) (Q:K) delta) (nu : D.nu=zeroNu (t:K) (Q:K) delta) :
    ∃ L R Eta : T, (x:K)*(L:K)=1-alpha ∧ D.lam*(R:K)=D.nu ∧ D.lam≠0 ∧ (Eta:K)=1-delta ∧
      planeR (IsLocalRing.residue T W)*IsLocalRing.residue T L=
        IsLocalRing.residue T a*planeP (IsLocalRing.residue T W) ∧
      840*(2*IsLocalRing.residue T W+1)*IsLocalRing.residue T R= -2*zeroGenericL (IsLocalRing.residue T W) ∧
      IsLocalRing.residue T Eta-1≠0 ∧ IsLocalRing.residue T Eta+2≠0 := by
  let ρ:=IsLocalRing.residue T
  have sx : ρ x=0:=small
  have H0 : D.h.map ρ=⟨ρ t,ρ W,1,0⟩:=h0
  have RH0 : D.rh.map ρ=⟨0,0,ρ W,2⟩:=rh0
  have RZ0 : D.rz.map ρ=⟨-1,0,0,0⟩:=rz0
  let C:=cofactors (zeroBorderCols (ρ a) (ρ t) (ρ W))
  have cm : D.cofs.map ρ=C:=by
    simp only [C,LiftedChart.cofs,LiftedChart.cols,map_cofactors,map_chartCols,
      sx,H0,RH0,RZ0,chartCols_at_zero,zeroBorderCols]
  have c0 : ρ D.cofs.k0=C.k0:=congrArg FourScalars.k0 cm
  have c1 : ρ D.cofs.k1=C.k1:=congrArg FourScalars.k1 cm
  have c2 : ρ D.cofs.k2=C.k2:=congrArg FourScalars.k2 cm
  have cLive : C.k0≠0:=zero_generic_first_ne (ρ a) (ρ t) (ρ W) hp na fit root
  have live : ρ D.cofs.k0≠0:=by rw [c0];exact cLive
  obtain ⟨L,R,lv,rv,nlam,lr,rr⟩:=D.first_residue_cofactor_ratios nx live
  have lf : ρ L*C.k0=C.k1:=by
    rw [c0,c1] at lr
    exact ((div_eq_iff cLive).mp lr.symm).symm
  have rf : ρ R*C.k0=C.k2:=by
    rw [c0,c2] at rr
    exact ((div_eq_iff cLive).mp rr.symm).symm
  obtain ⟨lread,rread⟩:=zero_generic_ratio_data (ρ a) (ρ t) (ρ W) (ρ L) (ρ R) hp fit root lf rf cLive
  have beta : (x:K)*(L:K)=1-alpha:=by rw [lv,mul_comm (x:K),div_mul_cancel₀ _ nx]
  have ratio : D.lam*(R:K)=D.nu:=by rw [rv,mul_comm D.lam,div_mul_cancel₀ _ nlam]
  have decomp:=ratio
  rw [lam,nu] at decomp
  have denLive : ρ t*ρ Q-ρ R≠0:=by
    rw [q0]
    exact zero_generic_eta_den_ne (ρ t) (ρ W) (ρ R) hp fit root rread
  obtain ⟨Eta,etaValue,etaFit⟩:=zero_integral_eta T x t Q R delta decomp small denLive
  rw [q0] at etaFit
  obtain ⟨e1,e2⟩:=zero_generic_eta_last_units (ρ t) (ρ W) (ρ R) (ρ Eta) hp fit root rread etaFit
  exact ⟨L,R,Eta,beta,ratio,nlam,etaValue,lread,rread,e1,e2⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
