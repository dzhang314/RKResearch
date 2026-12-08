module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentFirstRatioPencil
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! The one and zero charts use a stable right basis modulo the
original right base. The exact physical base multiple is removed
by a common rebase; no separate mass/clock/strict transformations. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {K : Type*} [Field K]

theorem first_ratio_left_head_map (T : ValuationSubring K) (x a b L : T) (alpha : K)
    (nx : (x:K)≠0) (fit : (x:K)*(L:K)=1-alpha) :
    (Head4.comb 1 (leftStar x a b) L (frontHead x a b).shift).map T.subtype=
      scaleHead (x:K)⁻¹ (leftShift alpha (frontHead (x:K) (a:K) (b:K))) := by
  rw [front_shift_split,←fit]
  apply Head4.eq_fields
  all_goals simp only [Head4.map,scaleHead,Head4.comb,Head4.shift,frontHead,leftStar,map_mul,map_add,map_zero,map_one,map_ofNat,map_pow,ValuationSubring.subtype_apply]
  all_goals field_simp [nx] <;> ring

theorem integral_pencil_of_decomposed_right (T : ValuationSubring K)
    (x a b R : T) (h rh rz l1 : Head4 T) (c4 c5 edge alpha lam nu gamma k : K)
    (r' : Head4 K)
    (p : Realized (x:K) c4 c5 edge (positiveBase (x:K) (frontHead (x:K) (a:K) (b:K)))
      (leftShift alpha (frontHead (x:K) (a:K) (b:K))) (positiveBase (x:K) (h.map T.subtype)) r')
    (decomp : r'=Head4.comb 1 (Head4.comb lam (rh.map T.subtype) nu (rz.map T.subtype))
      gamma (positiveBase (x:K) (h.map T.subtype)))
    (rv : lam*(R:K)=nu) (nl : lam≠0)
    (left : l1.map T.subtype=scaleHead k (leftShift alpha (frontHead (x:K) (a:K) (b:K)))) :
    ∃ P : IntegralPencil T x c4 c5 edge,
      P.l0=positiveBase x (frontHead x a b) ∧ P.l1=l1 ∧
      P.r0=positiveBase x h ∧ P.r1=Head4.comb 1 rh R rz := by
  let l0:=positiveBase x (frontHead x a b)
  let r0:=positiveBase x h
  let r1:=Head4.comb 1 rh R rz
  let r0K:=positiveBase (x:K) (h.map T.subtype)
  have ml0 : l0.map T.subtype=positiveBase (x:K) (frontHead (x:K) (a:K) (b:K)):=by
    apply Head4.eq_fields
    all_goals simp [l0,Head4.map,positiveBase,frontHead,Head4.comb,Head4.shift]
  have mr0 : r0.map T.subtype=r0K:=by
    simp [r0,r0K,positiveBase,Head4.map_comb,Head4.map_shift]
  have mr1 : r1.map T.subtype=Head4.comb 1 (rh.map T.subtype) (R:K) (rz.map T.subtype):=by
    simp [r1,Head4.map_comb]
  have n0 : Head4.comb 1 r0K 0 r'=r0K:=by
    apply Head4.eq_fields
    all_goals simp [Head4.comb]
  have n1 : Head4.comb (-(gamma*lam⁻¹)) r0K lam⁻¹ r'=r1.map T.subtype:=by
    rw [mr1,decomp,←rv]
    apply Head4.eq_fields
    all_goals simp only [Head4.comb]
    all_goals field_simp [nl] <;> ring
  have pl:=realized_scale_left_second p k
  have pr:=realized_right_rebase pl 1 0 (-(gamma*lam⁻¹)) lam⁻¹
  change Realized (x:K) c4 c5 edge (positiveBase (x:K) (frontHead (x:K) (a:K) (b:K)))
    (scaleHead k (leftShift alpha (frontHead (x:K) (a:K) (b:K))))
    (Head4.comb 1 r0K 0 r') (Head4.comb (-(gamma*lam⁻¹)) r0K lam⁻¹ r') at pr
  rw [←ml0,←left,n0,n1,←mr0] at pr
  exact ⟨⟨l0,l1,r0,r1,pr⟩,rfl,rfl,rfl,rfl⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
