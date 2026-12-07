module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfLinearInverse
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentIntegralPencil
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! Retain the actual supported field pencil while normalizing the
two half-linear alternates and removing the first-order left base.
All four final heads are integral and have exact middle-read shapes. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

section Ring
variable {R : Type*} [CommRing R]

theorem realized_scale_left_second {x c4 c5 edge : R} {l0 l1 r0 r1 : Head4 R}
    (p : Realized x c4 c5 edge l0 l1 r0 r1) (k : R) :
    Realized x c4 c5 edge l0 (scaleHead k l1) r0 r1 := by
  have h:=realized_left_rebase p 1 0 0 k
  have h0 : Head4.comb 1 l0 0 l1=l0:=by
    apply Head4.eq_fields
    all_goals simp [Head4.comb]
  have h1 : Head4.comb 0 l0 k l1=scaleHead k l1:=by
    apply Head4.eq_fields
    all_goals simp [Head4.comb,scaleHead]
  rw [h0,h1] at h
  exact h

end Ring

variable {K : Type*} [Field K] [CharZero K]

theorem half_linear_integral_pencil (T : ValuationSubring K)
    (x a b V W B R : T) (c4 c5 edge alpha delta : K)
    (D : LiftedChart T x a b (1-alpha))
    (family : RealizedRearFamily (x:K) (a:K) (b:K) c4 c5 edge alpha delta (V:K))
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (na : IsLocalRing.residue T a≠0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (center : 2*IsLocalRing.residue T V=1)
    (wval : (W:K)=(2*(V:K)-1)/(x:K))
    (hm : D.h.map T.subtype=simpleHead (x:K) (V:K))
    (rm : D.rh.map T.subtype=halfRhat (V:K) (W:K)) (rz : D.rz=D.h.shift)
    (bv : (B:K)=1-alpha) (b0 : IsLocalRing.residue T B= -1)
    (eta : (x:K)^2*(R:K)=1-delta)
    (jet : D.cofs.map (jetMap x 2)=
      cofactors (halfLinearCols (jetMap x 2 x) (jetMap x 2 a) (jetMap x 2 b))) :
    ∃ (P : IntegralPencil T x c4 c5 edge) (f g c e : T),
      P.l0=linearLeftBase x a b f g ∧ P.l1=linearLeftAlt x b c e ∧
      P.r0=positiveBase x D.h ∧ P.r1=Head4.comb 1 D.rh R D.rz := by
  obtain ⟨I,d,iv,corr⟩:=half_linear_inverse_data T x a b B alpha D nx small na hp bv b0 jet
  have nb : 1-alpha≠0:=by
    rw [←bv]
    exact coe_ne_zero_of_residue_ne T B (by rw [b0];exact neg_ne_zero.mpr one_ne_zero)
  obtain ⟨nvbar,n1bar⟩:=half_base_units T V center
  have nv : (V:K)≠0:=coe_ne_zero_of_residue_ne T V nvbar
  have n1 : (V:K)-1≠0:=coe_ne_zero_of_residue_ne T (V-1) n1bar
  have np0 : headP0 (V:K)≠0:=by
    unfold headP0
    exact mul_ne_zero (mul_ne_zero (by norm_num : (2:K)≠0) (pow_ne_zero 2 nv)) n1
  have coord : 2*(V:K)-1=(x:K)*(W:K):=by
    rw [wval,mul_comm (x:K),div_mul_cancel₀ _ nx]
  have rem:=half_remainder (x:K) (V:K) (W:K) nv n1 coord
  rw [←hm,←rm] at rem
  let l:=frontHead x a b
  let L:=frontHead (x:K) (a:K) (b:K)
  let l0:=positiveBase x l
  let l1:=Head4.comb 1 l.shift (x*I) (leftStar x a b)
  let r0:=positiveBase x D.h
  let r1:=Head4.comb 1 D.rh R D.rz
  have ml0 : l0.map T.subtype=positiveBase (x:K) L:=by
    apply Head4.eq_fields
    all_goals simp [l0,l,L,Head4.map,positiveBase,frontHead,Head4.comb,Head4.shift]
  have ml1 : l1.map T.subtype=Head4.comb 1 L.shift ((x:K)*(I:K)) (leftStar (x:K) (a:K) (b:K)):=by
    apply Head4.eq_fields
    all_goals simp [l1,l,L,Head4.map,Head4.comb,Head4.shift,frontHead,leftStar]
    exact Or.inl (Or.inl (Or.inl rfl))
  have mr0 : r0.map T.subtype=positiveBase (x:K) (D.h.map T.subtype):=by
    simp [r0,positiveBase,Head4.map_comb,Head4.map_shift]
  have mr1 : r1.map T.subtype=Head4.comb 1 (D.rh.map T.subtype) (R:K) (D.rz.map T.subtype):=by
    simp [r1,Head4.map_comb]
  have scaleL : scaleHead (1-alpha)⁻¹ (leftShift alpha L)=l1.map T.subtype:=by
    rw [front_shift_split,ml1,iv]
    apply Head4.eq_fields
    all_goals simp only [scaleHead,Head4.comb]
    all_goals field_simp [nb] <;> ring
  have scaleR : scaleHead ((x:K)^2)⁻¹ (rightShift delta (D.h.map T.subtype))=
      r1.map T.subtype:=by
    rw [rear_shift_split,rem,←eta,mr1,rz,Head4.map_shift]
    apply Head4.eq_fields
    all_goals simp only [scaleHead,Head4.comb]
    all_goals field_simp [nx] <;> ring
  have p:=family (headP0 (V:K))⁻¹
  rw [normalize_simple_head (x:K) (V:K) np0,←hm] at p
  have pl:=realized_scale_left_second p (1-alpha)⁻¹
  have pr:=realized_scale_right_second pl ((x:K)^2)⁻¹
  change Realized (x:K) c4 c5 edge (positiveBase (x:K) L)
    (scaleHead (1-alpha)⁻¹ (leftShift alpha L))
    (positiveBase (x:K) (D.h.map T.subtype))
    (scaleHead ((x:K)^2)⁻¹ (rightShift delta (D.h.map T.subtype))) at pr
  rw [←ml0,scaleL,←mr0,scaleR] at pr
  let P0 : IntegralPencil T x c4 c5 edge:=⟨l0,l1,r0,r1,pr⟩
  let P:=P0.leftRebase 1 (-(a-1)*x) 0 1
  have shapes:=half_linear_left_shapes x a b I d corr
  have pl1 : P.l1=l1:=by
    apply Head4.eq_fields
    all_goals simp [P,P0,IntegralPencil.leftRebase,Head4.comb]
  exact ⟨P,-(a-1)*a*d,b*(a-2)-2*(a-1)*b*d*x,a*d,2*b*d,
    shapes.2,pl1.trans shapes.1,rfl,rfl⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
