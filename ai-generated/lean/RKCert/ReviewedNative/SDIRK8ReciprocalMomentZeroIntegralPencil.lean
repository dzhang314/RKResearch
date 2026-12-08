module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroLift
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentDecomposedPencil
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section

/-! The actual doubled zero-chart basis and its complement equation.
The same integral-rebase theorem is used for all three root factors.
The second right alternative is never divided before lambda is live. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {K : Type*} [Field K]

theorem zero_lifted_residue_heads (T : ValuationSubring K) (x a b W t Q J : T)
    (alpha : K) (D : LiftedChart T x a b (1-alpha))
    (small : IsLocalRing.residue T x=0) (relation : 2*t-Q^2=x*J*Q*t)
    (q0 : IsLocalRing.residue T Q=IsLocalRing.residue T W)
    (h : D.h=zeroHead t Q) (rh : D.rh=zeroRhat Q) (rz : D.rz=zeroRz x J) :
    2*IsLocalRing.residue T t=(IsLocalRing.residue T W)^2 ∧
    D.h.map (IsLocalRing.residue T)=⟨IsLocalRing.residue T t,IsLocalRing.residue T W,1,0⟩ ∧
    D.rh.map (IsLocalRing.residue T)=⟨0,0,IsLocalRing.residue T W,2⟩ ∧
    D.rz.map (IsLocalRing.residue T)=⟨-1,0,0,0⟩ := by
  let ρ:=IsLocalRing.residue T
  have sx : ρ x=0:=small
  have qs : ρ Q=ρ W:=q0
  have e:=congrArg ρ relation
  simp only [map_sub,map_mul,map_pow,map_ofNat,sx,zero_mul,qs] at e
  refine ⟨sub_eq_zero.mp e,?_,?_,?_⟩
  · rw [h]
    apply Head4.eq_fields
    all_goals simp [zeroHead,Head4.map] <;> exact q0
  · rw [rh]
    apply Head4.eq_fields
    all_goals simp [zeroRhat,Head4.map,map_ofNat] <;> exact q0
  · rw [rz]
    apply Head4.eq_fields
    · change ρ (-1:T) = -1; rw [map_neg,map_one]
    · change ρ (x*J)=0; rw [map_mul,sx,zero_mul]
    · exact map_zero ρ
    · exact map_zero ρ

theorem zero_integral_eta (T : ValuationSubring K) (x t Q R : T) (delta : K)
    (ratio : zeroLam (x:K) (Q:K) delta*(R:K)=zeroNu (t:K) (Q:K) delta)
    (small : IsLocalRing.residue T x=0)
    (live : IsLocalRing.residue T t*IsLocalRing.residue T Q-IsLocalRing.residue T R≠0) :
    ∃ Eta : T, (Eta:K)=1-delta ∧
      IsLocalRing.residue T Eta*(IsLocalRing.residue T t*IsLocalRing.residue T Q-
        IsLocalRing.residue T R)=2*IsLocalRing.residue T R := by
  let ρ:=IsLocalRing.residue T
  have sx : ρ x=0:=small
  let den:=t*Q-R
  let num:=R*zeroDen x Q
  have fit : (1-delta)*(den:K)=(num:K):=by
    change (zeroDen (x:K) (Q:K)+(1-delta))*(R:K)=(1-delta)*(Q:K)*(t:K) at ratio
    change (1-delta)*((t:K)*(Q:K)-(R:K))=(R:K)*zeroDen (x:K) (Q:K)
    linear_combination -ratio
  have d0 : ρ den=ρ t*ρ Q-ρ R:=by simp [den]
  have n0 : ρ num=2*ρ R:=by
    simp [num,zeroDen,sx,map_ofNat,mul_comm]
  have dLive : ρ den≠0:=by rw [d0];exact live
  obtain ⟨Eta,etaValue,etaRead⟩:=integral_quotient_of_fit T den num (1-delta) fit dLive
  refine ⟨Eta,etaValue,?_⟩
  rw [etaRead,n0,d0]
  exact div_mul_cancel₀ _ live

variable [CharZero K]

theorem zero_integral_pencil (T : ValuationSubring K) (x a b V t Q J R : T)
    (c4 c5 edge alpha delta : K) (D : LiftedChart T x a b (1-alpha))
    (family : RealizedRearFamily (x:K) (a:K) (b:K) c4 c5 edge alpha delta (V:K))
    (nx : (x:K)≠0) (center : IsLocalRing.residue T V=0)
    (hp : (1031:IsLocalRing.ResidueField T)=0)
    (tval : (t:K)=zeroT (x:K) (V:K)) (qval : (Q:K)=zeroQ (x:K) (V:K))
    (relation : 2*t-Q^2=x*J*Q*t)
    (h : D.h=zeroHead t Q) (rh : D.rh=zeroRhat Q) (rz : D.rz=zeroRz x J)
    (lam : D.lam=zeroLam (x:K) (Q:K) delta) (nu : D.nu=zeroNu (t:K) (Q:K) delta)
    (ratio : D.lam*(R:K)=D.nu) (nlam : D.lam≠0)
    (l1 : Head4 T) (k : K)
    (left : l1.map T.subtype=scaleHead k (leftShift alpha (frontHead (x:K) (a:K) (b:K)))) :
    ∃ P : IntegralPencil T x c4 c5 edge,
      P.l0=positiveBase x (frontHead x a b) ∧ P.l1=l1 ∧
      P.r0=positiveBase x D.h ∧ P.r1=Head4.comb 1 D.rh R D.rz := by
  let ρ:=IsLocalRing.residue T
  have n1bar : ρ (V-1)≠0:=by norm_num [ρ,center,map_ofNat]
  have n2bar : ρ (V-2)≠0:=by
    simpa [ρ,center,map_ofNat] using neg_ne_zero.mpr (residue_two_ne hp)
  have n1 : (V:K)-1≠0:=coe_ne_zero_of_residue_ne T (V-1) n1bar
  have n2 : (V:K)-2≠0:=coe_ne_zero_of_residue_ne T (V-2) n2bar
  have hm : D.h.map T.subtype=zeroHead (t:K) (Q:K):=by
    rw [h]
    apply Head4.eq_fields
    all_goals simp [Head4.map,zeroHead]
  have rm : D.rh.map T.subtype=zeroRhat (Q:K):=by
    rw [rh]
    apply Head4.eq_fields
    all_goals simp [Head4.map,zeroRhat]
    rfl
  have zm : D.rz.map T.subtype=zeroRz (x:K) (J:K):=by
    rw [rz]
    apply Head4.eq_fields
    all_goals simp [Head4.map,zeroRz]
  have p:=family (2*headP2 (V:K)*(x:K)^2)⁻¹
  rw [normalize_zero_head (x:K) (V:K) nx n1 n2,←tval,←qval,←hm] at p
  have scaled:=realized_scale_right_second p (zeroDen (x:K) (Q:K))
  have rel : 2*(t:K)-(Q:K)^2=(x:K)*(J:K)*(Q:K)*(t:K):=congrArg Subtype.val relation
  have decomp:=zero_shift_scaled (x:K) (t:K) (Q:K) (J:K) delta rel
  rw [←hm,←rm,←zm,←lam,←nu] at decomp
  exact integral_pencil_of_decomposed_right T x a b R D.h D.rh D.rz l1
    c4 c5 edge alpha D.lam D.nu (zeroGamma (Q:K) delta) k _ scaled decomp ratio nlam left

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
