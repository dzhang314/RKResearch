module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentBlowupZero
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentLiftedChart
import Mathlib.Tactic.NormNum

@[expose] public section

/-! The normalized zero-center chart has integral t,q,k and the
exact relation 2t−q²=xkqt. Its doubled alternate and 2−xq factor
are the actual stable basis, including the cases of small q or t. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {K : Type*} [Field K] [CharZero K]

theorem zero_lifted_chart (T : ValuationSubring K) (x a b V : T)
    (c4 c5 edge alpha delta : K)
    (p : RealizedRearFamily (x:K) (a:K) (b:K) c4 c5 edge alpha delta (V:K))
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (na : IsLocalRing.residue T a≠0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (center : IsLocalRing.residue T V=0) (nv : (V:K)≠0) :
    ∃ (W t Q J : T) (D : LiftedChart T x a b (1-alpha)),
      (W:K)=zeroW (x:K) (V:K) ∧ (t:K)=zeroT (x:K) (V:K) ∧
      (Q:K)=zeroQ (x:K) (V:K) ∧ (J:K)=zeroK (V:K) ∧
      2*t-Q^2=x*J*Q*t ∧ IsLocalRing.residue T Q=IsLocalRing.residue T W ∧
      D.h=zeroHead t Q ∧ D.rh=zeroRhat Q ∧ D.rz=zeroRz x J ∧
      D.lam=zeroLam (x:K) (Q:K) delta ∧ D.nu=zeroNu (t:K) (Q:K) delta ∧
      (3*(IsLocalRing.residue T W*(IsLocalRing.residue T W+1))+1)*
        (5*(IsLocalRing.residue T W*(IsLocalRing.residue T W+1))+1)*
        ZeroGuards.genericG (IsLocalRing.residue T W*(IsLocalRing.residue T W+1))=0 := by
  let ρ:=IsLocalRing.residue T
  have n1bar : ρ (V-1)≠0:=by norm_num [ρ,center,map_ofNat]
  have n2bar : ρ (V-2)≠0:=by
    simpa [ρ,center,map_ofNat] using neg_ne_zero.mpr (residue_two_ne hp)
  have ncbar : ρ (2*V-1)≠0:=by norm_num [ρ,center,map_ofNat]
  have n1 : (V:K)-1≠0:=coe_ne_zero_of_residue_ne T (V-1) n1bar
  have n2 : (V:K)-2≠0:=coe_ne_zero_of_residue_ne T (V-2) n2bar
  have nc : 2*(V:K)-1≠0:=coe_ne_zero_of_residue_ne T (2*V-1) ncbar
  let W : T:=⟨(V:K)/(x:K),zero_blowup_mem T x a b V c4 c5 edge alpha delta p
    nx small na hp center n2⟩
  have wval : (W:K)=zeroW (x:K) (V:K):=rfl
  have nw : (W:K)≠0:=div_ne_zero nv nx
  have dt : ρ ((V-1)*(V-2))≠0:=by
    rw [map_mul]
    exact mul_ne_zero n1bar n2bar
  have dq : ρ ((V-1)^2)≠0:=by
    rw [map_pow]
    exact pow_ne_zero 2 n1bar
  have dj : ρ ((V-1)*(2*V-1))≠0:=by
    rw [map_mul]
    exact mul_ne_zero n1bar ncbar
  let t:=unitQuotient T (W^2) ((V-1)*(V-2)) dt
  let Q:=unitQuotient T (-W*(2*V-1)) ((V-1)^2) dq
  let J:=unitQuotient T (2*V^2-6*V+3) ((V-1)*(2*V-1)) dj
  have tval : (t:K)=zeroT (x:K) (V:K):=coe_unitQuotient T _ _ dt
  have qval : (Q:K)=zeroQ (x:K) (V:K):=coe_unitQuotient T _ _ dq
  have jval : (J:K)=zeroK (V:K):=coe_unitQuotient T _ _ dj
  have nt : (t:K)≠0:=by
    rw [tval,zeroT]
    exact div_ne_zero (pow_ne_zero 2 nw) (mul_ne_zero n1 n2)
  have nq : (Q:K)≠0:=by
    rw [qval,zeroQ]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr nw) nc) (pow_ne_zero 2 n1)
  have denQ : ρ (zeroDen x Q)≠0:=by
    simpa [ρ,zeroDen,small,map_ofNat] using residue_two_ne hp
  have nd : zeroDen (x:K) (Q:K)≠0:=
    coe_ne_zero_of_residue_ne T (zeroDen x Q) denQ
  have rel : 2*t-Q^2=x*J*Q*t:=by
    apply Subtype.ext
    change 2*(t:K)-(Q:K)^2=(x:K)*(J:K)*(Q:K)*(t:K)
    rw [tval,qval,jval]
    exact zero_parameter_relation (x:K) (V:K) nx n1 n2 nc
  have relK : 2*(t:K)-(Q:K)^2=(x:K)*(J:K)*(Q:K)*(t:K):=
    congrArg Subtype.val rel
  have rel0 : 2*ρ t=(ρ Q)^2:=by
    have e:=congrArg ρ rel
    have xs : ρ x=0:=small
    simp only [map_sub,map_mul,map_pow,map_ofNat,xs,zero_mul] at e
    exact sub_eq_zero.mp e
  have qread : ρ Q=-(ρ W)*(2*ρ V-1)/(ρ V-1)^2:=by
    simpa only [map_neg,map_mul,map_sub,map_ofNat,map_one,map_pow] using
      residue_unitQuotient T (-W*(2*V-1)) ((V-1)^2) dq
  have q0 : ρ Q=ρ W:=by
    rw [qread,show ρ V=0 from center]
    norm_num
  let h:=zeroHead t Q
  let rh:=zeroRhat Q
  let rz:=zeroRz x J
  have hm : h.map T.subtype=zeroHead (t:K) (Q:K):=by
    apply Head4.eq_fields
    all_goals simp [h,Head4.map,zeroHead]
  have rm : rh.map T.subtype=zeroRhat (Q:K):=by
    apply Head4.eq_fields
    all_goals simp [rh,Head4.map,zeroRhat]
    rfl
  have zm : rz.map T.subtype=zeroRz (x:K) (J:K):=by
    apply Head4.eq_fields
    all_goals simp [rz,Head4.map,zeroRz]
  have pp:=p (2*headP2 (V:K)*(x:K)^2)⁻¹
  rw [normalize_zero_head (x:K) (V:K) nx n1 n2,←tval,←qval] at pp
  have ker : Kernel (chartCols (x:K) (a:K) (b:K) (h.map T.subtype)
      (rh.map T.subtype) (rz.map T.subtype))
      (physicalKernel (x:K) (1-alpha) (zeroLam (x:K) (Q:K) delta)
        (zeroNu (t:K) (Q:K) delta)):=by
    rw [hm,rm,zm]
    exact zero_chart_kernel pp relK nx
  let D : LiftedChart T x a b (1-alpha):=
    ⟨h,rh,rz,zeroLam (x:K) (Q:K) delta,zeroNu (t:K) (Q:K) delta,
      zero_basis_live (x:K) (t:K) (Q:K) delta nt nq nd,ker⟩
  have h0 : h.map ρ=⟨ρ t,ρ Q,1,0⟩:=by
    apply Head4.eq_fields
    all_goals simp [h,zeroHead,Head4.map]
  have r0 : rh.map ρ=⟨0,0,ρ Q,2⟩:=by
    apply Head4.eq_fields
    all_goals simp [rh,zeroRhat,Head4.map,map_ofNat]
  have z0 : rz.map ρ=⟨-1,0,0,0⟩:=by
    apply Head4.eq_fields
    all_goals simp [rz,zeroRz,Head4.map]
    exact Or.inl small
  have root:=zero_chart_residue_root ρ (D.segre_zero nx) small na hp (ρ t) (ρ Q) rel0 h0 r0 z0
  rw [q0] at root
  exact ⟨W,t,Q,J,D,wval,tval,qval,jval,rel,q0,rfl,rfl,rfl,rfl,rfl,root⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
