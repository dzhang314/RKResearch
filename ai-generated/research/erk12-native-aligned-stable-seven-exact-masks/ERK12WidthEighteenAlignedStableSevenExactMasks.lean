module

public import ERK12WidthEighteenMinimumAlignedStableSevenRawMarks

import Mathlib.Tactic.NormNum

@[expose] public section

/-! # Exact raw residual marks in the aligned stable seven-zero chart -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix Classical

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The actual Legendre origin supplies a nonzero unit-terminal read
in the pure quintic. The actual sixth space is just its clock spread. -/
theorem actual_minimum_stable_seven_unit_terminal_quintic
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6 = 6) {t : Fin 18} (live : b t ≠ 0)
    (unit : nodes A t = 1)
    (same : (zeroSpace A 5 ⊓ ghostSpace b : Submodule K (Fin 18 → K)) =
      zeroSpace A 6 ⊓ ghostSpace b)
    (seven : (physicalZeroSites b).card = 7) :
    ∃ q ∈ zeroSpace A 5, q t ≠ 0 := by
  obtain ⟨_,_,_,_,v,raw,_,_,model⟩ :=
    actual_minimum_stable_seven_saturated_origin strict ho f6 same seven
  have vt : v t = 0 := (mul_eq_zero.mp (mem_ghostSpace.mp raw t)).resolve_left live
  rw [(actual_minimum_quintic_clock_spread_exact strict ho f6).2] at model
  change v - evalNodes A (minimumLegendreSix K) ∈
    zeroSpace A 5 ⊔ (zeroSpace A 5).map (diag (nodes A)) at model
  obtain ⟨q,q5,_,⟨r,r5,rfl⟩,e⟩ := Submodule.mem_sup.mp model
  by_cases qt : q t = 0
  · refine ⟨r,r5,?_⟩
    intro rt
    have h := congrFun e t
    have l1 : (minimumLegendreSix K).eval 1 = 1 := by
      rw [minimum_legendre_six_eval]
      norm_num
    simp only [Pi.add_apply,Pi.sub_apply,diag_apply,evalNodes_apply,vt,unit,l1,
      qt,rt,mul_zero,add_zero,zero_sub] at h
    exact (neg_ne_zero.mpr one_ne_zero) h.symm
  · exact ⟨q,q5,qt⟩

/-- In the genuine stable seven-zero aligned chart, the weighted
pure quintic provides the exact fifth row after the four h-marks.
Neither this decomposition nor the masks changes the tableau. -/
theorem actual_minimum_aligned_stable_seven_terminal_split
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6 = 6) {t : Fin 18} (last : LastActive b t)
    (first : firstSeed A b = 0)
    (same : (zeroSpace A 5 ⊓ ghostSpace b : Submodule K (Fin 18 → K)) =
      zeroSpace A 6 ⊓ ghostSpace b)
    (seven : (physicalZeroSites b).card = 7) :
    ∃ q ∈ zeroSpace A 5, q t ≠ 0 ∧
      annih (treeSpace A 6) = back A b 4 ⊔ K ∙ diag b q := by
  obtain ⟨_,D,_,_⟩ :=
    actual_minimum_aligned_stable_seven_raw_marks strict ho f6 last first same seven
  obtain ⟨q,q5,qt⟩ := actual_minimum_stable_seven_unit_terminal_quintic
    strict ho f6 last.live D.terminalUnit same seven
  let W := annih (treeSpace A 6)
  let V := back A b 4
  let ρ := diag b q
  have inc : V ≤ W := back_annih ho 6 4 (by decide)
  have rwW : finrank K W = 5 := by
    have h := finrank_annih (treeSpace A 6)
    rw [Fintype.card_fin] at h
    change WidthTreeRank A 6 + finrank K W = 18 at h
    rw [(actual_width_eighteen_frame strict ho).numerical6,f6] at h
    omega
  have dV : finrank K V = 4 := (D.measured.flagExact 4 (by decide)).1
  have lW : ρ ∈ W := paid_pure_weighted_image (m:=5) (n:=6) ho (by decide)
    (Submodule.mem_map_of_mem q5)
  have nl : ρ ∉ V := by
    intro lV
    have h : ρ ∈ weightedBand (reflectedClock A) (quadraticSeed A b) 4 :=
      D.hBand 4 (by decide) ▸ lV
    obtain ⟨P,_,eq⟩ := mem_weightedBand.mp h
    have atT := congrFun eq t
    rw [weightedEval_apply,D.hTerminalZero,mul_zero] at atT
    exact (mul_ne_zero last.live qt) atT.symm
  have addInc : V ⊔ K ∙ ρ ≤ W := sup_le inc
    ((Submodule.span_singleton_le_iff_mem _ _).mpr lW)
  have adj : V < V ⊔ K ∙ ρ := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro e
    apply nl
    rw [e]
    exact (show K ∙ ρ ≤ V ⊔ K ∙ ρ from le_sup_right) (Submodule.mem_span_singleton_self ρ)
  have rank := Submodule.finrank_lt_finrank_of_lt adj
  refine ⟨q,q5,qt,?_⟩
  exact (Submodule.eq_of_le_of_finrank_le addInc (by omega)).symm

omit [CharZero K] in
private theorem masked_span_zero {ρ : Fin 18 → K}
    (I : (Fin 18 → K) →ₗ[K] (Fin 18 → K)) (zero : I ρ = 0) :
    (K ∙ ρ).map I = ⊥ := by
  apply bot_unique
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [map_smul,zero,smul_zero]
  exact Submodule.zero_mem _

/-- Both physical raw masks, including the one that excludes the
original origin, see exactly three residual-active abscissae. -/
theorem actual_minimum_aligned_stable_seven_exact_raw_marks
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6 = 6) {t : Fin 18} (last : LastActive b t)
    (first : firstSeed A b = 0)
    (same : (zeroSpace A 5 ⊓ ghostSpace b : Submodule K (Fin 18 → K)) =
      zeroSpace A 6 ⊓ ghostSpace b)
    (seven : (physicalZeroSites b).card = 7) :
    (weightedSites (reflectedClock A) (ghostRestrictRow b (quadraticSeed A b))).card = 3 ∧
      (weightedSites (reflectedClock A) (minimumInternalH A b)).card = 3 := by
  obtain ⟨_,D,_,_⟩ :=
    actual_minimum_aligned_stable_seven_raw_marks strict ho f6 last first same seven
  obtain ⟨q,q5,qt,splitW⟩ :=
    actual_minimum_aligned_stable_seven_terminal_split strict ho f6 last first same seven
  obtain ⟨b0,_,maskRank,_,_⟩ :=
    actual_minimum_stable_seven_saturated_origin strict ho f6 same seven
  let a := minimumInternalMaskWeights b
  have k5 := ((actual_minimum_stable_raw_high_census strict ho f6 same).2.2 (by omega)).1
  have atSix : WidthGhostRank A b 6 = 3 := by
    change finrank K (zeroSpace A 6 ⊓ ghostSpace b : Submodule K (Fin 18 → K)) = 3
    rw [←same]
    exact k5
  have sites : (physicalZeroSites a).card = 6 := by
    change (physicalZeroSites (minimumInternalMaskWeights b)).card = 6
    rw [minimum_internal_raw_mask_zero_sites,Finset.card_erase_of_mem
      (mem_physicalZeroSites.mpr b0),seven]
  have innerRank : finrank K ((annih (treeSpace A 6)).map (diag (ghostIndicator a))) = 3 := by
    have paid := ghost_inf_masked_annihilator_rank a (treeSpace A 6)
    rw [finrank_ghostSpace_eq_card,sites] at paid
    change finrank K (ghostSpace (minimumInternalMaskWeights b) ⊓ treeSpace A 6 :
      Submodule K (Fin 18 → K)) +
      finrank K ((annih (treeSpace A 6)).map (diag (ghostIndicator a))) = 6 at paid
    rw [←actual_anchored_raw_six_eq_internal_mask strict ho] at paid
    change WidthGhostRank A b 6 + _ = _ at paid
    omega
  have count (u : Fin 18 → K) (kill : diag (ghostIndicator u) (diag b q) = 0)
      (rank : finrank K ((annih (treeSpace A 6)).map (diag (ghostIndicator u))) = 3) :
      (weightedSites (reflectedClock A) (ghostRestrictRow u (quadraticSeed A b))).card = 3 := by
    rw [splitW,Submodule.map_sup,masked_span_zero _ kill,sup_bot_eq,D.hBand 4 (by decide),
      masked_weightedBand_eq,weightedBand_rank_min] at rank
    omega
  exact ⟨count b (LinearMap.mem_ker.mp (diag_b_image_avoids_ghost_mask b q)) maskRank,
    count a (minimum_internal_ghost_mask_kills_output q) innerRank⟩

#print axioms actual_minimum_stable_seven_unit_terminal_quintic
#print axioms actual_minimum_aligned_stable_seven_terminal_split
#print axioms actual_minimum_aligned_stable_seven_exact_raw_marks

end

end RKResearch.Certified.Graded.ERK12.WidthEighteen
