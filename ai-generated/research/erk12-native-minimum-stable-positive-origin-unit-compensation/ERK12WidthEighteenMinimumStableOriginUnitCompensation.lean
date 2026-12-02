module

public import ERK12WidthEighteenMinimumStableOriginHeadFloor

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Terminal compensation at the genuinely repeated unit clock -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.OneEscape RKCert.Endpoint RKCert.Endpoint.WeightedClock
open ERK11PaidPrefix ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix Classical

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

private theorem minimum_origin_balanced_banks_mem_E6
    {t : Fin 18} (D : MinimumAlignedDelayed A b t) {ρ v : Fin 18 → K}
    (split : annih (treeSpace A 6) = back A b 4 ⊔ K ∙ ρ)
    (hbank : ∀ P : K[X], row (weightedEval (reflectedClock A) (quadraticSeed A b) P) v = 0)
    (dual : row ρ v = 0) : v ∈ treeSpace A 6 := by
  rw [←annih_annih (treeSpace A 6)]
  apply mem_annih.mpr
  intro z zW
  rw [split] at zW
  obtain ⟨w,wB,x,xline,rfl⟩ := Submodule.mem_sup.mp zW
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp xline
  rw [D.hBand 4 (by decide)] at wB
  obtain ⟨P,_,rfl⟩ := mem_weightedBand.mp wB
  have r0 : row v (weightedEval (reflectedClock A) (quadraticSeed A b) P) = 0 := by
    rw [row_apply,dotProduct_comm,←row_apply]
    exact hbank P
  have r1 : row v ρ = 0 := by rw [row_apply,dotProduct_comm,←row_apply]; exact dual
  rw [map_add,map_smul,r0,r1,smul_zero,add_zero]

theorem minimum_origin_balanced_compensate_E6
    {t : Fin 18} (D : MinimumAlignedDelayed A b t) {ρ v : Fin 18 → K}
    (split : annih (treeSpace A 6) = back A b 4 ⊔ K ∙ ρ) (live : ρ t ≠ 0)
    (hbank : ∀ P : K[X], row (weightedEval (reflectedClock A) (quadraticSeed A b) P) v = 0) :
    v - (row ρ v / ρ t) • coordinate t ∈ treeSpace A 6 := by
  apply minimum_origin_balanced_banks_mem_E6 D split
  · intro P
    rw [map_sub,map_smul,row_coordinate,weightedEval_apply,D.hTerminalZero,mul_zero,hbank P,
      smul_zero,sub_zero]
  · rw [map_sub,map_smul,row_coordinate,smul_eq_mul,div_mul_cancel₀ _ live,sub_self]

/-- At the unit clock, the common true head amplitude prevents a
terminal-compensated, short h-balanced column from carrying any
nonzero exterior living component. The correction has zero
ordinary mass and all original pure-sextic probes vanish. -/
theorem actual_minimum_positive_origin_balanced_unit_short_no_living
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (k6 : WidthGhostRank A b 6=3)
    {t : Fin 18} (last : LastActive b t) {U : Submodule K (Fin 18 → K)}
    {w : Fin 18 → K} (F : MinimumStableOriginFrame A b t U w)
    {S : Finset (Fin 18)} (s6 : S.card≤6) (st : t∈S) (s0 : (0:Fin 18)∉S)
    {v : Fin 18→K} (support : ∀ i∉S,v i=0)
    (unit : ∀ i,v i≠0 → reflectedClock A i=0)
    (balance : ∀ P : K[X],row (weightedEval (reflectedClock A) (quadraticSeed A b) P) v=0) :
    ∀ i,i≠t→b i≠0→v i=0 := by
  let ρ := diag b w
  let a := row b v/b t
  let ζ := v-a•coordinate (K:=K) t
  have hspot : reflectedClock A t=0 := by
    change (1:K)-nodes A t=0
    rw [F.delayed.terminalUnit,sub_self]
  have atOther (i : Fin 18) (it : i≠t) : ζ i=v i := by simp [ζ,coordinate,it]
  have tail (i : Fin 18) (off : i∉S) : ζ i=0 := by
    have it : i≠t := by intro e; subst i; exact off st
    rw [atOther i it]
    exact support i off
  have atUnit (i : Fin 18) (nz : ζ i≠0) : reflectedClock A i=0 := by
    by_cases e : i=t
    · rwa [e]
    · exact unit i (atOther i e ▸ nz)
  have qmass : row ρ v=w t*row b v := by
    simp only [ρ,row_apply,dotProduct,Finset.mul_sum,diag_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases vi : v i=0
    · simp [vi]
    by_cases bi : b i=0
    · simp [bi]
    have hi := unit i vi
    change (1:K)-nodes A i=0 at hi
    rw [minimum_stable_origin_unit_amplitudes F last bi (sub_eq_zero.mp hi).symm]
    ring
  have ζ6 : ζ∈treeSpace A 6 := by
    apply minimum_origin_balanced_banks_mem_E6 F.delayed F.split
    · intro P
      rw [show ζ=v-a•coordinate t from rfl,map_sub,map_smul,row_coordinate,
          weightedEval_apply,F.delayed.hTerminalZero,mul_zero,balance P,smul_zero,sub_zero]
    · rw [show ζ=v-a•coordinate t from rfl,map_sub,map_smul,row_coordinate,
          qmass,smul_eq_mul]
      change w t*row b v-(row b v/b t)*(b t*w t)=0
      rw [←mul_assoc (row b v/b t) (b t) (w t),div_mul_cancel₀ _ last.live]
      ring
  have net : row b ζ=0 := by
    rw [show ζ=v-a•coordinate t from rfl,map_sub,map_smul,row_coordinate,smul_eq_mul]
    change row b v-(row b v/b t)*b t=0
    rw [div_mul_cancel₀ _ last.live,sub_self]
  have pure : ζ∈zeroSpace A 6 := by
    apply origin_paid_probes_pure strict ho (q:=6) (by decide) (by decide) ζ6 (tail 0 s0)
    intro k _
    have same : probe A b k ζ=row b ζ := by
      simp only [probe,row_apply,dotProduct]
      apply Finset.sum_congr rfl
      intro i _
      by_cases zi : ζ i=0
      · simp [zi]
      have h := atUnit i zi
      change (1:K)-nodes A i=0 at h
      simp [(sub_eq_zero.mp h).symm]
    rw [same,net]
  have raw := actual_minimum_stable_positive_origin_small_pure_support_raw ho f6 k6 last F pure s6 tail
  intro i it bi
  rw [←atOther i it]
  exact (mul_eq_zero.mp (mem_ghostSpace.mp raw i)).resolve_left bi

#print axioms minimum_origin_balanced_compensate_E6
#print axioms actual_minimum_positive_origin_balanced_unit_short_no_living

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
