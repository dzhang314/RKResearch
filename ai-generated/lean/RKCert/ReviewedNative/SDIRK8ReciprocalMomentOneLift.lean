module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentBlowupOne
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentLiftedChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! At residue one the stable integral right basis uses q=w²t
with t explicitly in x³T. The actual first alternate is multiplied
by the earned unit 1−xw. The cubic root equation is exact. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {K : Type*} [Field K] [CharZero K]

theorem one_lifted_chart (T : ValuationSubring K) (x a b V : T)
    (c4 c5 edge alpha delta : K)
    (p : RealizedRearFamily (x:K) (a:K) (b:K) c4 c5 edge alpha delta (V:K))
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (na : IsLocalRing.residue T a≠0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (center : IsLocalRing.residue T V=1)
    (n1 : (V:K)-1≠0) (n2 : (V:K)-2≠0) :
    ∃ (W Q t C : T) (D : LiftedChart T x a b (1-alpha)),
      (W:K)=oneW (x:K) (V:K) ∧ (Q:K)=oneQ (x:K) (V:K) ∧
      (t:K)=oneT (x:K) (V:K) ∧ Q=W^2*t ∧ t=x^3*C ∧
      D.h=oneHead W Q ∧ D.rh=oneRhat Q ∧ D.rz=oneRz W Q t ∧
      D.lam=oneLam (x:K) (W:K) (Q:K) delta ∧ D.nu=oneNu (W:K) delta ∧
      (2*IsLocalRing.residue T W+1)*
        ((8*IsLocalRing.residue T W+4)^2-5)=0 := by
  let ρ:=IsLocalRing.residue T
  have nvbar : ρ V≠0:=by rw [show ρ V=1 from center];exact one_ne_zero
  have ncbar : ρ (2*V-1)≠0:=by norm_num [ρ,center,map_ofNat]
  have n2bar : ρ (V-2)≠0:=by norm_num [ρ,center,map_ofNat]
  have nv : (V:K)≠0:=coe_ne_zero_of_residue_ne T V nvbar
  have nc : 2*(V:K)-1≠0:=coe_ne_zero_of_residue_ne T (2*V-1) ncbar
  obtain ⟨np0,np1,_A,_B,_D⟩:=rear_ratios_cancelled (V:K) nv n1 nc n2
  let Y : T:=⟨((V:K)-1)/(x:K),one_blowup_mem T x a b V c4 c5 edge alpha delta p
    nx small na hp center n2⟩
  have den : ρ ((2*V-1)*(V-2))≠0:=by
    rw [map_mul]
    exact mul_ne_zero ncbar n2bar
  let W:=unitQuotient T (-V*Y) ((2*V-1)*(V-2)) den
  have wval : (W:K)=oneW (x:K) (V:K):=by
    rw [show (W:K)=((-V*Y:T):K)/(((2*V-1)*(V-2):T):K) from coe_unitQuotient T _ _ den]
    change (-(V:K)*(((V:K)-1)/(x:K)))/((2*(V:K)-1)*((V:K)-2))=_
    unfold oneW headP0 headP1
    field_simp [nx,nv,nc,n2] <;> ring
  have nw : (W:K)≠0:=by
    rw [wval,oneW]
    exact div_ne_zero np0 (mul_ne_zero nx np1)
  have dC : ρ (V^3)≠0:=by
    rw [map_pow]
    exact pow_ne_zero 3 nvbar
  let C:=unitQuotient T (-(2*V-1)*(V-2)^2) (V^3) dC
  let t : T:=x^3*C
  let Q : T:=W^2*t
  have cval : (C:K)=-(2*(V:K)-1)*((V:K)-2)^2/(V:K)^3:=
    coe_unitQuotient T _ _ dC
  have tval : (t:K)=oneT (x:K) (V:K):=by
    change (x:K)^3*(C:K)=_
    rw [cval]
    unfold oneT
    ring
  have qval : (Q:K)=oneQ (x:K) (V:K):=by
    change (W:K)^2*(t:K)=_
    rw [wval,tval,←one_parameter_relation (x:K) (V:K) nx nv nc n2]
  have t0 : ρ t=0:=by simp [ρ,t,small]
  have Q0 : ρ Q=0:=by simp [Q,t0]
  have denW : ρ (oneDen x W)≠0:=by simp [ρ,oneDen,small]
  have nd : oneDen (x:K) (W:K)≠0:=coe_ne_zero_of_residue_ne T (oneDen x W) denW
  let h:=oneHead W Q
  let rh:=oneRhat Q
  let rz:=oneRz W Q t
  have hm : h.map T.subtype=oneHead (W:K) (Q:K):=by
    apply Head4.eq_fields
    all_goals simp [h,Head4.map,oneHead]
  have rm : rh.map T.subtype=oneRhat (Q:K):=by
    apply Head4.eq_fields
    all_goals simp [rh,Head4.map,oneRhat]
    exact Or.inl rfl
  have zm : rz.map T.subtype=oneRz (W:K) (Q:K) (t:K):=by
    apply Head4.eq_fields
    all_goals simp [rz,Head4.map,oneRz]
    exact Or.inl (Or.inl (Or.inl rfl))
  have pp:=p ((x:K)*headP1 (V:K))⁻¹
  rw [normalize_one_head (x:K) (V:K) nx np1,←wval,←qval] at pp
  have rel : (Q:K)=(W:K)^2*(t:K):=rfl
  have ker : Kernel (chartCols (x:K) (a:K) (b:K) (h.map T.subtype)
      (rh.map T.subtype) (rz.map T.subtype))
      (physicalKernel (x:K) (1-alpha) (oneLam (x:K) (W:K) (Q:K) delta) (oneNu (W:K) delta)):=by
    rw [hm,rm,zm]
    exact one_chart_kernel pp rel nx
  let D : LiftedChart T x a b (1-alpha):=
    ⟨h,rh,rz,oneLam (x:K) (W:K) (Q:K) delta,oneNu (W:K) delta,
      one_basis_live (x:K) (W:K) (Q:K) delta nw nd,ker⟩
  have h0 : h.map ρ=⟨ρ W,1,0,0⟩:=by
    apply Head4.eq_fields
    all_goals simp [h,oneHead,Head4.map,Q0]
  have r0 : rh.map ρ=e2:=by
    apply Head4.eq_fields
    all_goals simp [rh,oneRhat,Head4.map,Head4.e2,Q0]
  have z0 : rz.map ρ=⟨-1,0,0,0⟩:=by
    apply Head4.eq_fields
    all_goals simp [rz,oneRz,Head4.map,t0]
  have root:=one_chart_residue_root ρ (D.segre_zero nx) small na hp (ρ W) h0 r0 z0
  exact ⟨W,Q,t,C,D,wval,qval,tval,rfl,rfl,rfl,rfl,rfl,rfl,rfl,root⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
