module
public import SDIRKSevenRearVisibility
public import SDIRKSevenAAKappaZero
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch
open RKResearch.Certified.Graded
open Module
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

theorem actual_weighted_cubic_le_one_of_ghost
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hn : ∀ i,A i i≠0)
    (hm : 0<(ghostSet b).card) : finrank K ((zeroSpace A 3).map (diag b))≤1 := by
  have h := ghost_census ho ha hn
  have r := (grade_three_rank ho ha hn).2
  have z := finrank_map_add_inf_ker (zeroSpace A 3) (diag b)
  rw [←ghostSpace_ker b] at z
  omega

/-- With any zero weight, a visible quadratic defect has exactly one
physical clock on its weighted support. No sign test or ordered-field
hypothesis is needed. -/
theorem actual_visible_ghost_single_clock
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hn : ∀ i,A i i≠0)
    (hm : 0<(ghostSet b).card) (v : weightedSeed A b≠0) :
    ∃ x : K, ∀ i, b i≠0 → SDIRKSix.seed A i≠0 → nodes A i=x := by
  let V := (zeroSpace A 3).map (diag b)
  let w := diag b (SDIRKSix.seed A)
  have hw : w∈V := Submodule.mem_map_of_mem
    (zeroSpace_mono A (by decide : 2≤3) (SDIRKSix.seed_zero A))
  have hc : diag b (diag (nodes A) (SDIRKSix.seed A))∈V :=
    Submodule.mem_map_of_mem (diag_zeroSpace A 2 (SDIRKSix.seed_zero A))
  have v' : w≠0 := v
  have eq : (K ∙ w)=V := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem w V).mpr hw)
    (by rw [finrank_span_singleton v']; exact actual_weighted_cubic_le_one_of_ghost ho ha hn hm)
  rw [←eq] at hc
  obtain ⟨x,e⟩ := Submodule.mem_span_singleton.mp hc
  refine ⟨x,fun i hb hg => ?_⟩
  have h := congrFun e i
  change x*(b i*SDIRKSix.seed A i)=b i*(nodes A i*SDIRKSix.seed A i) at h
  apply mul_right_cancel₀ (mul_ne_zero hb hg)
  linear_combination -h

theorem actual_visible_ghosts_at_most_two
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hn : ∀ i,A i i≠0)
    (v : weightedSeed A b≠0) : (ghostSet b).card≤2 := by
  have h := ghost_census ho ha hn
  have r := (grade_three_rank ho ha hn).2
  have z := finrank_map_add_inf_ker (zeroSpace A 3) (diag b)
  rw [←ghostSpace_ker b] at z
  let V := (zeroSpace A 3).map (diag b)
  let w := diag b (SDIRKSix.seed A)
  have hw : w∈V := Submodule.mem_map_of_mem
    (zeroSpace_mono A (by decide : 2≤3) (SDIRKSix.seed_zero A))
  have v' : w≠0 := v
  have p := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem w V).mpr hw)
  rw [finrank_span_singleton v'] at p
  change 1≤finrank K ((zeroSpace A 3).map (diag b)) at p
  omega

/-- Literal tail of a visible-ghost candidate. The weight at index 5
is earned from the terminal defect, not silently divided by. -/
structure VisibleGhostTail (γ : K) (A : Matrix (Fin 8) (Fin 8) K) (b : Fin 8→K) : Prop where
  b5 : b 5≠0
  kappa : arithmeticKappa (rearFirstGap γ A)=0
  atTerminal : ∀ i, b i≠0 → SDIRKSix.seed A i≠0 → nodes A i=nodes A 7
  count : (ghostSet b).card≤2

theorem actual_visible_ghost_tail
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (v : weightedSeed A b≠0) (hm : 0<(ghostSet b).card) : VisibleGhostTail γ A b := by
  have hn (i : Fin 8) : A i i≠0 := hd i ▸ hγ
  obtain ⟨b7,b6,_,dist,_⟩ := terminal_chronology ho ha hd hγ
  have g7 := (terminal_seed_formula ho ha hd hγ).1 v
  have b5 := actual_rear_weight_live_of_seed ho ha hd hγ g7
  obtain ⟨x,hx⟩ := actual_visible_ghost_single_clock ho ha hn hm v
  have single i (bi : b i≠0) (gi : SDIRKSix.seed A i≠0) : nodes A i=nodes A 7 :=
    (hx i bi gi).trans (hx 7 b7 g7).symm
  have g6 : SDIRKSix.seed A 6=0 := by
    by_contra g
    exact dist (single 6 b6 g).symm
  have g6' : seed γ⁻¹ A 6=0 := by
    rw [seed_scale]
    change (γ⁻¹)^2*SDIRKSix.seed A 6=0
    rw [g6,mul_zero]
  have k := (actual_rear_local_reads ho ha hd hγ b5).seed1
  rw [actual_rearQuad_eq_seed ho ha hd hγ g7] at k
  change (endScale γ⁻¹ A)⁻¹*seed γ⁻¹ A 6=arithmeticKappa (rearFirstGap γ A) at k
  rw [g6',mul_zero] at k
  exact ⟨b5,k.symm,single,actual_visible_ghosts_at_most_two ho ha hn v⟩

#print axioms actual_visible_ghost_single_clock
#print axioms actual_visible_ghost_tail
end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
