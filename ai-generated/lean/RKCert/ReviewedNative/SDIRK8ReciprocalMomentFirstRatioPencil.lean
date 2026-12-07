module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfLinearPencil
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! A live first cofactor gives a uniform integral pencil after
dividing the left alternative by x and the right by its actual
remainder scale. This applies to the nonlinear half, one and zero
charts whenever both first-cofactor ratios are integral. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {K : Type*} [Field K]

theorem integral_pencil_of_first_ratios (T : ValuationSubring K) (x a b L R : T)
    (h rh : Head4 T) (c4 c5 edge alpha delta lam : K)
    (p : Realized (x:K) c4 c5 edge (positiveBase (x:K) (frontHead (x:K) (a:K) (b:K)))
      (leftShift alpha (frontHead (x:K) (a:K) (b:K)))
      (positiveBase (x:K) (h.map T.subtype)) (rightShift delta (h.map T.subtype)))
    (rem : rightRemainder (h.map T.subtype)=scaleHead lam (rh.map T.subtype))
    (lv : (x:K)*(L:K)=1-alpha) (rv : lam*(R:K)=1-delta) (nx : (x:K)≠0) (nl : lam≠0) :
    ∃ P : IntegralPencil T x c4 c5 edge,
      P.l0=positiveBase x (frontHead x a b) ∧
      P.l1=Head4.comb 1 (leftStar x a b) L (frontHead x a b).shift ∧
      P.r0=positiveBase x h ∧ P.r1=Head4.comb 1 rh R h.shift := by
  let l:=frontHead x a b
  let lK:=frontHead (x:K) (a:K) (b:K)
  let l0:=positiveBase x l
  let l1:=Head4.comb 1 (leftStar x a b) L l.shift
  let r0:=positiveBase x h
  let r1:=Head4.comb 1 rh R h.shift
  have ml0 : l0.map T.subtype=positiveBase (x:K) lK:=by
    apply Head4.eq_fields
    all_goals simp [l0,l,lK,Head4.map,positiveBase,frontHead,Head4.comb,Head4.shift]
  have ml1 : l1.map T.subtype=Head4.comb 1 (leftStar (x:K) (a:K) (b:K)) (L:K) lK.shift:=by
    apply Head4.eq_fields
    all_goals simp [l1,l,lK,Head4.map,Head4.comb,Head4.shift,frontHead,leftStar]
    exact Or.inl (Or.inl rfl)
  have mr0 : r0.map T.subtype=positiveBase (x:K) (h.map T.subtype):=by
    simp [r0,positiveBase,Head4.map_comb,Head4.map_shift]
  have mr1 : r1.map T.subtype=Head4.comb 1 (rh.map T.subtype) (R:K) (h.map T.subtype).shift:=by
    simp [r1,Head4.map_comb,Head4.map_shift]
  have scaleL : scaleHead (x:K)⁻¹ (leftShift alpha lK)=l1.map T.subtype:=by
    rw [front_shift_split,ml1,←lv]
    apply Head4.eq_fields
    all_goals simp only [scaleHead,Head4.comb]
    all_goals field_simp [nx] <;> ring
  have scaleR : scaleHead lam⁻¹ (rightShift delta (h.map T.subtype))=r1.map T.subtype:=by
    rw [rear_shift_split,rem,←rv,mr1]
    apply Head4.eq_fields
    all_goals simp only [scaleHead,Head4.comb]
    all_goals field_simp [nl] <;> ring
  have pl:=realized_scale_left_second p (x:K)⁻¹
  have pr:=realized_scale_right_second pl lam⁻¹
  change Realized (x:K) c4 c5 edge (positiveBase (x:K) lK)
    (scaleHead (x:K)⁻¹ (leftShift alpha lK))
    (positiveBase (x:K) (h.map T.subtype))
    (scaleHead lam⁻¹ (rightShift delta (h.map T.subtype))) at pr
  rw [←ml0,scaleL,←mr0,scaleR] at pr
  exact ⟨⟨l0,l1,r0,r1,pr⟩,rfl,rfl,rfl,rfl⟩

/-- A live integral cross denominator pays the original quotient and
its exact residue, not just nonvanishing in the fraction field. -/
theorem integral_quotient_of_fit (T : ValuationSubring K) (d n : T) (y : K)
    (fit : y*(d:K)=(n:K)) (live : IsLocalRing.residue T d≠0) :
    ∃ A : T, (A:K)=y ∧ IsLocalRing.residue T A=
      IsLocalRing.residue T n/IsLocalRing.residue T d := by
  refine ⟨unitQuotient T n d live,?_,residue_unitQuotient T n d live⟩
  rw [coe_unitQuotient]
  exact (div_eq_iff (coe_ne_zero_of_residue_ne T d live)).2 fit.symm

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
