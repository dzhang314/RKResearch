module

public import ERK12WidthEighteenAlignedStableSevenUnitUnique
public import ERK12ProtectedClockPools

import Mathlib.Tactic.Ring

@[expose] public section

/-! # Genuine stable-seven small-support pure reads -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.OneEscape RKCert.Endpoint RKCert.Endpoint.WeightedClock
open ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix Classical

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

omit [CharZero K] in
private theorem map_head_to_weighted_band {s n : ℕ} (c a w : Fin s → K)
    (U : Submodule K (Fin s → K)) (raw : U ≤ ghostSpace a) :
    (chain (diag c) U w n).map (diag a) ≤ weightedBand c (diag a w) n := by
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨u,hu,P,degree,rfl⟩ := HeadFiber.exists_poly hv
  refine mem_weightedBand.mpr ⟨P,degree,?_⟩
  ext i
  have z := mem_ghostSpace.mp (raw hu) i
  simp only [weightedEval_apply,diag_apply,Pi.add_apply,mul_add,z,zero_add]
  ring

private theorem head_first_eight_moments (ho : HasOrder 12 A b)
    {U : Submodule K (Fin 18 → K)} {w : Fin 18 → K} (H : MinimumLiveHead A 2 U w) :
    ∀ k < 8, clockMoment b (nodes A) w k = 0 := by
  have chain := (clock_chain_le_iff (T:=diag (nodes A)) (U:=U) (w:=w) 2).mp H.five.ge
  -- The selected powers are actual members of F5, not new arbitrary polynomials.
  have w5 : w ∈ zeroSpace A 5 := by
    have paid := chain.2 0 (by decide)
    rw [pow_zero] at paid
    exact paid
  have cw5 : diag (nodes A) w ∈ zeroSpace A 5 := by
    simpa only [pow_one] using chain.2 1 (by decide)
  have probe_eq (z : Fin 18 → K) (k : ℕ) : clockMoment b (nodes A) z k = probe A b k z := by
    simp only [clockMoment,probe,row_apply,dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    ring
  intro k small
  by_cases le6 : k ≤ 6
  · rw [probe_eq]
    exact probe_zeroSpace ho (by omega) w5
  · have e : k = 6 + 1 := by omega
    rw [e]
    calc
      _ = clockMoment b (nodes A) (diag (nodes A) w) 6 := by
        simp only [clockMoment,row_apply,dotProduct,diag_apply,pow_succ]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = probe A b 6 (diag (nodes A) w) := probe_eq _ _
      _ = 0 := probe_zeroSpace ho (by decide) cw5

/-- The eight exact weighted head moments, together with the sole
living unit row, force at least nine distinct active living head
abscissae, even with arbitrary signed physical weights. -/
theorem actual_minimum_stable_seven_head_living_clock_floor
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6 = 6) {t : Fin 18} (live : b t ≠ 0)
    (unit : nodes A t = 1)
    (same : (zeroSpace A 5 ⊓ ghostSpace b : Submodule K (Fin 18 → K)) =
      zeroSpace A 6 ⊓ ghostSpace b)
    (seven : (physicalZeroSites b).card = 7)
    {U : Submodule K (Fin 18 → K)} {w : Fin 18 → K} (H : MinimumLiveHead A 2 U w) :
    9 ≤ (weightedSites (nodes A) (diag b w)).card := by
  have unique := actual_minimum_stable_seven_living_unit_unique strict ho f6 live unit same seven
  have raw : U ≤ ghostSpace b := by
    have uEq := ((actual_minimum_stable_raw_high_census strict ho f6 same).2.2 (by omega)).2 H
    rw [uEq.2]
    exact inf_le_right
  obtain ⟨q,q5,qt⟩ := actual_minimum_stable_seven_unit_terminal_quintic
    strict ho f6 live unit same seven
  have wt : w t ≠ 0 := by
    intro zero
    rw [H.five] at q5
    obtain ⟨u,uU,P,_,eq⟩ := HeadFiber.exists_poly q5
    have u0 : u t = 0 := (mul_eq_zero.mp (mem_ghostSpace.mp (raw uU) t)).resolve_left live
    exact qt (by simpa only [Pi.add_apply,weightedEval_apply,u0,zero,mul_zero,zero_add]
      using congrFun eq t)
  have onePool : clockCharge b (nodes A) w 1 ≠ 0 := by
    intro zero
    obtain ⟨j,jt,atOne,tapj⟩ := zero_clock_pool_has_other zero unit (mul_ne_zero live wt)
    apply jt (unique j ?_ atOne)
    intro bj
    exact tapj (by rw [bj,zero_mul])
  have covers : allPoolSites b (nodes A) w ⊆ weightedSites (nodes A) (diag b w) := by
    intro z hz
    obtain ⟨i,ci,nonzero⟩ := clockPool_live_witness (Finset.mem_filter.mp hz).2
    exact mem_weightedSites.mpr ⟨i,nonzero,ci⟩
  by_contra! small
  exact onePool (clock_pools_zero_of_moments b (nodes A) w 8
    ((Finset.card_le_card covers).trans (by omega)) (head_first_eight_moments ho H) 1)

/-- Any genuinely grade-six pure vector confined to six or fewer
physical sites is entirely raw in the stable seven-zero chart.
The support may contain both living and raw rows a priori. -/
theorem actual_minimum_stable_seven_small_pure_support_raw
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6 = 6) {t : Fin 18} (live : b t ≠ 0)
    (unit : nodes A t = 1)
    (same : (zeroSpace A 5 ⊓ ghostSpace b : Submodule K (Fin 18 → K)) =
      zeroSpace A 6 ⊓ ghostSpace b)
    (seven : (physicalZeroSites b).card = 7)
    {v : Fin 18 → K} (pure : v ∈ zeroSpace A 6) {S : Finset (Fin 18)}
    (size : S.card ≤ 6) (support : ∀ i ∉ S, v i = 0) :
    v ∈ ghostSpace b := by
  obtain ⟨r,U,w,H⟩ := actual_minimum_live_head strict ho f6
  obtain ⟨r2,uEq⟩ :=
    ((actual_minimum_stable_raw_high_census strict ho f6 same).2.2 (by omega)).2 H
  subst r
  have uRaw : U ≤ ghostSpace b := by rw [uEq]; exact inf_le_right
  have many := actual_minimum_stable_seven_head_living_clock_floor strict ho f6 live unit same seven H
  have inW : diag b v ∈ weightedBand (nodes A) (diag b w) 3 := by
    rw [H.six] at pure
    exact map_head_to_weighted_band (nodes A) b w U uRaw (Submodule.mem_map_of_mem pure)
  obtain ⟨Q,deg,eq⟩ := mem_weightedBand.mp inW
  let L := S.image (nodes A)
  let T := weightedSites (nodes A) (diag b w)
  have cardL : L.card ≤ 6 := Finset.card_image_le.trans size
  have cardD : 3 ≤ (T \ L).card := by
    have sh := Finset.card_le_card_sdiff_add_card (s:=T) (t:=L)
    change 9 ≤ T.card at many
    omega
  have roots (z : K) (hz : z ∈ T \ L) : Q.eval z = 0 := by
    obtain ⟨active,off⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨i,inI,ci⟩ := mem_weightedSites.mp active
    have notI : i ∉ S := fun iS => off (Finset.mem_image.mpr ⟨i,iS,ci⟩)
    have z0 := congrFun eq i
    rw [weightedEval_apply,ci,diag_apply b v,support i notI,mul_zero] at z0
    exact (mul_eq_zero.mp z0).resolve_right inI
  have q0 : Q = 0 := eq_zero_of_degree_lt_of_eval_finset_eq_zero _
    (deg.trans_le (WithBot.coe_le_coe.mpr cardD)) roots
  exact mem_ghostSpace.mpr (fun i => by
    have read := congrFun eq i
    rw [q0,map_zero,Pi.zero_apply] at read
    exact read.symm)

#print axioms actual_minimum_stable_seven_head_living_clock_floor
#print axioms actual_minimum_stable_seven_small_pure_support_raw

end

end RKResearch.Certified.Graded.ERK12.WidthEighteen
