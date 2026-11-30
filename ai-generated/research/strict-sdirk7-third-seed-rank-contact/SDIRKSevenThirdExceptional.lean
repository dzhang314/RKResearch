module
public import SDIRKSevenActualThirdContact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

theorem third_seed_cubic_spacings {u : K} (h : thirdSeedCubic u=0) :
    u≠0 ∧ u≠1 ∧ u≠2 := by
  refine ⟨?_,?_,?_⟩
  all_goals
    intro e
    rw [e] at h
    norm_num [thirdSeedCubic] at h

private theorem rank_ratio_one (z u : K) :
    thirdSeedRankRatio z u 1=u*((u-2)*(z-1)-1) := by
  norm_num [thirdSeedRankRatio,arithmeticH,arithmeticKappa]
  ring

private theorem rank_ratio_two (z u : K) :
    thirdSeedRankRatio z u 2=4*u*(u-2) := by
  norm_num [thirdSeedRankRatio,arithmeticH,arithmeticKappa]
  ring

private def thirdOneQuintic (u : K) : K :=
  37*u^5-269*u^4+538*u^3-94*u^2-355*u-97

private def thirdOneQuadratic (u : K) : K := 612*u^2-1617*u-614

set_option maxHeartbeats 3000000 in
private theorem q_one_at_rank_horizon (u : K) (un : u≠2) :
    720*(u-2)^4*causalQ ((u-1)/(u-2)) (arithmeticCoeffs u) (arithmeticCoeffs 1)=
      (u-1)^2*thirdOneQuintic u := by
  norm_num [causalQ,causalAdvance,betaCross,arithmeticCoeffs,thirdOneQuintic,
    Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.factorial]
  field_simp [sub_ne_zero.mpr un]
  ring

theorem no_AA_missing_third_opposite_two (z u : K)
    (h : AAMissingThirdContact z u 2) : False := by
  have hv : thirdSeedCubic (2:K)≠0 := by norm_num [thirdSeedCubic]
  have r := h.either.resolve_right hv
  rw [rank_ratio_two] at r
  obtain ⟨u0,_,u2⟩ := third_seed_cubic_spacings h.firstCubic
  exact mul_ne_zero (mul_ne_zero (by norm_num) u0) (sub_ne_zero.mpr u2) r

theorem no_AA_missing_third_opposite_one (z u : K)
    (h : AAMissingThirdContact z u 1) : False := by
  have hv : thirdSeedCubic (1:K)≠0 := by norm_num [thirdSeedCubic]
  have r := h.either.resolve_right hv
  rw [rank_ratio_one] at r
  obtain ⟨u0,u1,u2⟩ := third_seed_cubic_spacings h.firstCubic
  have rt := (mul_eq_zero.mp r).resolve_left u0
  have tz : z=(u-1)/(u-2) := (eq_div_iff (sub_ne_zero.mpr u2)).mpr (by linear_combination rt)
  have g := q_one_at_rank_horizon u u2
  have q := h.q
  rw [tz] at q
  rw [q,mul_zero] at g
  have p : thirdOneQuintic u=0 :=
    (mul_eq_zero.mp g.symm).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr u1))
  have hc := h.firstCubic
  have bb : (3:K)*thirdOneQuadratic u=0 := by
    unfold thirdOneQuadratic thirdOneQuintic thirdSeedCubic at *
    linear_combination 16*p-(148*u^2-632*u+145)*hc
  have b0 := (mul_eq_zero.mp bb).resolve_left (by norm_num : (3:K)≠0)
  have d : (306119408:K)=0 := by
    unfold thirdSeedCubic thirdOneQuadratic at *
    linear_combination (185162436*u-521545473)*hc+
      (-1210212*u^2+3841860*u-2197411)*b0
  norm_num at d

/-- A missing third seed automatically pays all four exceptional-stride
guards in the classification; there is no exceptional finite premise. -/
theorem AAMissingThirdContact.avoids_one_two {z u v : K} (h : AAMissingThirdContact z u v) :
    u≠1 ∧ u≠2 ∧ v≠1 ∧ v≠2 := by
  obtain ⟨_,a,b⟩ := third_seed_cubic_spacings h.firstCubic
  refine ⟨a,b,?_,?_⟩
  · intro e
    subst v
    exact no_AA_missing_third_opposite_one z u h
  · intro e
    subst v
    exact no_AA_missing_third_opposite_two z u h

#print axioms AAMissingThirdContact.avoids_one_two
end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
