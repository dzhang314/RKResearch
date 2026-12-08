module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroIntegralPencil
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOneLinearClockDeck
import Mathlib.Tactic.NormNum

@[expose] public section

/-! Shared unit-inverse left basis for either exceptional zero factor.
No new determinant formula appears here: the previously paid unit
left head and actual doubled zero-chart right basis are reused. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {K : Type*} [Field K] [CharZero K]

theorem zero_exception_pencil (T : ValuationSubring K) (x a b V W t Q J I R : T)
    (c4 c5 edge alpha delta : K) (D : LiftedChart T x a b (1-alpha))
    (family : RealizedRearFamily (x:K) (a:K) (b:K) c4 c5 edge alpha delta (V:K))
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0) (center : IsLocalRing.residue T V=0)
    (hp : (1031:IsLocalRing.ResidueField T)=0)
    (tval : (t:K)=zeroT (x:K) (V:K)) (qval : (Q:K)=zeroQ (x:K) (V:K))
    (relation : 2*t-Q^2=x*J*Q*t) (h : D.h=zeroHead t Q)
    (rh : D.rh=zeroRhat Q) (rz : D.rz=zeroRz x J)
    (lam : D.lam=zeroLam (x:K) (Q:K) delta) (nu : D.nu=zeroNu (t:K) (Q:K) delta)
    (iv : (I:K)*(1-alpha)=1) (ratio : D.lam*(R:K)=D.nu) (nlam : D.lam≠0)
    (h0 : D.h.map (IsLocalRing.residue T)=⟨IsLocalRing.residue T t,IsLocalRing.residue T W,1,0⟩)
    (rh0 : D.rh.map (IsLocalRing.residue T)=⟨0,0,IsLocalRing.residue T W,2⟩)
    (rz0 : D.rz.map (IsLocalRing.residue T)=⟨-1,0,0,0⟩) :
    ∃ P : IntegralPencil T x c4 c5 edge,
      P.l0=positiveBase x (frontHead x a b) ∧
      P.l1=Head4.comb 1 (frontHead x a b).shift (x*I) (leftStar x a b) ∧
      P.l0.map (IsLocalRing.residue T)=e0 ∧ P.l1.map (IsLocalRing.residue T)=e1 ∧
      P.r0.map (IsLocalRing.residue T)=⟨IsLocalRing.residue T t,IsLocalRing.residue T W,1,0⟩ ∧
      P.r1.map (IsLocalRing.residue T)=⟨-IsLocalRing.residue T R,0,IsLocalRing.residue T W,2⟩ := by
  let ρ:=IsLocalRing.residue T
  have sx : ρ x=0 := small
  have H0 : D.h.map ρ=⟨ρ t,ρ W,1,0⟩ := h0
  have RH0 : D.rh.map ρ=⟨0,0,ρ W,2⟩ := rh0
  have RZ0 : D.rz.map ρ=⟨-1,0,0,0⟩ := rz0
  let l:=Head4.comb 1 (frontHead x a b).shift (x*I) (leftStar x a b)
  have left:=one_unit_left_head_map T x a b I alpha iv
  obtain ⟨P,l0,l1,r0,r1⟩:=zero_integral_pencil T x a b V t Q J R c4 c5 edge alpha delta D family
    nx center hp tval qval relation h rh rz lam nu ratio nlam l (I:K) left
  have L0 : P.l0.map ρ=e0:=by
    rw [l0,positiveBase,Head4.map_comb,Head4.map_shift]
    apply Head4.eq_fields
    all_goals simp [Head4.map,frontHead,Head4.shift,Head4.comb,Head4.e0,sx,map_ofNat]
  have L1 : P.l1.map ρ=e1:=by
    rw [l1]
    apply Head4.eq_fields
    all_goals simp [l,Head4.comb,Head4.map,leftStar,frontHead,Head4.shift,Head4.e1,sx,map_ofNat]
  have R0 : P.r0.map ρ=⟨ρ t,ρ W,1,0⟩:=by
    rw [r0,positiveBase,Head4.map_comb,Head4.map_shift,H0]
    apply Head4.eq_fields
    all_goals simp [Head4.comb,Head4.shift,sx,map_ofNat]
  have R1 : P.r1.map ρ=⟨-ρ R,0,ρ W,2⟩:=by
    rw [r1,Head4.map_comb,map_one,RH0,RZ0]
    apply Head4.eq_fields
    all_goals simp [Head4.comb]
  exact ⟨P,l0,l1,L0,L1,R0,R1⟩

theorem zero_normalized_head_map (T : ValuationSubring K) (x V t Q : T)
    (nx : (x:K)≠0) (center : IsLocalRing.residue T V=0)
    (hp : (1031:IsLocalRing.ResidueField T)=0)
    (tval : (t:K)=zeroT (x:K) (V:K)) (qval : (Q:K)=zeroQ (x:K) (V:K)) :
    scaleHead (2*headP2 (V:K)*(x:K)^2)⁻¹ (signedHead (x:K) (V:K))=(zeroHead t Q).map T.subtype := by
  let ρ:=IsLocalRing.residue T
  have n1bar : ρ (V-1)≠0:=by norm_num [ρ,center,map_ofNat]
  have n2bar : ρ (V-2)≠0:=by simpa [ρ,center,map_ofNat] using neg_ne_zero.mpr (residue_two_ne hp)
  have n1 : (V:K)-1≠0:=coe_ne_zero_of_residue_ne T (V-1) n1bar
  have n2 : (V:K)-2≠0:=coe_ne_zero_of_residue_ne T (V-2) n2bar
  rw [normalize_zero_head (x:K) (V:K) nx n1 n2,←tval,←qval]
  apply Head4.eq_fields
  all_goals simp [zeroHead,Head4.map]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
