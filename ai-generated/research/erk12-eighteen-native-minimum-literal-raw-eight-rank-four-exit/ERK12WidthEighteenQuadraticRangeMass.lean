module
public import ERK12WidthEighteenMinimumLiteralRawLivingDual
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

theorem original_weighted_range_raw_mask
    (a c h : Fin 18→K) :
    ((weightedEval c h).range).map (diag (ghostIndicator a))=
      (weightedEval c (ghostRestrictRow a h)).range := by
  ext w
  constructor
  · intro hw
    obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hw
    obtain ⟨P,rfl⟩ := hv
    exact ⟨P,(masked_weightedEval_eq a c h P).symm⟩
  · rintro ⟨P,rfl⟩
    exact Submodule.mem_map.mpr ⟨weightedEval c h P,⟨P,rfl⟩,masked_weightedEval_eq a c h P⟩

/-- If a true grade-nine annihilator has at most ten active
reflected labels, its entire reflected polynomial range already
has zero last-row (constant) mass. No signed square is used. -/
theorem original_reflected_range_constant_mass_zero {h : Fin 18→K}
    (paid : h∈annih (treeSpace A 9))
    (small : (weightedSites (reflectedClock A) h).card≤10) :
    ∀ w∈(weightedEval (reflectedClock A) h).range,row w 1=0 := by
  intro w hw
  rw [←weightedBand_eq_range _ _ 10 small] at hw
  obtain ⟨P,pd,rfl⟩ := mem_weightedBand.mp hw
  have degree : P.natDegree≤9 := by
    by_cases z : P=0
    · simp [z]
    rw [degree_eq_natDegree z] at pd
    have d : P.natDegree<10 := by exact_mod_cast pd
    omega
  let Y : K[X] := 1-X
  have ydeg : Y.natDegree≤1 := (natDegree_sub_le _ _).trans (by simp)
  have comp : (P.comp Y).natDegree≤9 := by
    apply natDegree_comp_le.trans
    simpa only [Nat.mul_one] using Nat.mul_le_mul degree ydeg
  have read : row h (evalNodes A (P.comp Y))=0 :=
    mem_annih.mp paid _ (evalNodes_mem_treeSpace A _ comp)
  calc
    row (weightedEval (reflectedClock A) h P) 1 = row h (evalNodes A (P.comp Y)) := by
      simp only [row_apply,dotProduct,Pi.one_apply,mul_one,weightedEval_apply,evalNodes_apply]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Y,eval_comp,eval_sub,eval_one,eval_X,reflectedClock,Pi.sub_apply,Pi.one_apply]
      exact mul_comm _ _
    _=0 := read

/-- An element of the entire reflected multiplier range with zero
raw read belongs to the actual E6 annihilator once constant mass
vanishes throughout that range. Pure parts vanish by entirely
raw F6; multiplying the unrestricted scalar multiplier pays
every ordinary clock test, with no reverse-order transfer. -/
theorem original_reflected_range_living_support_paid {h w : Fin 18→K}
    (ho : HasOrder 12 A b) (raw : zeroSpace A 6≤ghostSpace b)
    (mass : ∀ v∈(weightedEval (reflectedClock A) h).range,row v 1=0)
    (inside : w∈(weightedEval (reflectedClock A) h).range)
    (living : w∈ghostSpace (ghostIndicator b)) :
    w∈annih (treeSpace A 6) := by
  have monomial (k : ℕ) : row w (normTree A (clockTree k))=0 := by
    obtain ⟨P,e⟩ := inside
    let Q := P*(1-X)^k
    have pay := mass (weightedEval (reflectedClock A) h Q) ⟨Q,rfl⟩
    calc
      row w (normTree A (clockTree k))=row (weightedEval (reflectedClock A) h Q) 1 := by
        rw [←e,normTree_clockTree]
        simp only [row_apply,dotProduct,Pi.one_apply,mul_one,weightedEval_apply]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Q,eval_mul,eval_pow,eval_sub,eval_one,eval_X,reflectedClock,Pi.sub_apply,
          Pi.one_apply,sub_sub_cancel]
        ring
      _=0 := pay
  have pure (v : Fin 18→K) (hv : v∈zeroSpace A 6) : row w v=0 := by
    simp only [row_apply,dotProduct]
    apply Finset.sum_eq_zero
    intro i _
    by_cases bi : b i=0
    · rw [ghost_indicator_kernel_zero_on_raw living bi,zero_mul]
    · have zero : v i=0 := (mul_eq_zero.mp (mem_ghostSpace.mp (raw hv) i)).resolve_left bi
      rw [zero,mul_zero]
  have coeff (a : Fin 7→K) : row w (coeffEval A 6 a)=0 := by
    rw [coeffEval_apply,map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_smul,monomial j.val,smul_zero]
  apply mem_annih.mpr
  intro v hv
  rw [treeSpace_coeff_sup ho (by decide : 7≤12)] at hv
  obtain ⟨_,⟨a,rfl⟩,p,hp,rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add,coeff,pure p hp,add_zero]

#print axioms original_reflected_range_constant_mass_zero
#print axioms original_reflected_range_living_support_paid

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
