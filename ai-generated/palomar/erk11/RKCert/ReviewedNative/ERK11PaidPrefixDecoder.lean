module

public import RKCert.ReviewedNative.ERKGradeFiveSurplus
public import RKCert.ReviewedNative.TerminalCapacity
public import RKCert.ReviewedNative.ERK11PaidPrefixProfiles

@[expose] public section

/-! # Native order-eleven paid prefix decoder

The first ten actual coordinates cannot carry all five positive taps
on the whole degree-five rooted space. This works on the reviewed
`HasOrder`, not a list of scalar clock tests standing in for it.
-/
namespace RKResearch.Certified.Graded.ERK11PaidPrefix
open RKResearch FiniteRootedTree Module
open scoped Classical Matrix FiniteRootedTree
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- Unrestricted reviewed entrance to the order-eleven equality stage. -/
theorem order_eleven_at_least_sixteen {s : ℕ} {A : Matrix (Fin s) (Fin s) K}
    {b : Fin s → K} (ha : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 11 A b) :
    16 ≤ s := by
  have h5 := grade_five_surplus_of_reviewed_order ha ho (by decide)
  have sep := coeff_separated ho (q := 5) (by decide)
  have rk := treeSpace_rank_eq_of_separation ho (q := 5) (by decide) sep
  have cost := Reverse.backward_endpoint_count ha ho 5 4 (by decide) (by decide)
  omega

/-- Literal sixteen-row saturation and an actual live last coefficient,
proved rather than stipulated. -/
theorem order_eleven_fin16_paid_frame {A : Matrix (Fin 16) (Fin 16) K}
    {b : Fin 16 → K} (ha : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 11 A b) :
    finrank K (zeroSpace A 5)=5 ∧ finrank K (treeSpace A 5)=11 ∧
      Reverse.LastActive b (Fin.last 15) ∧ Reverse.OddHorizon A b 5 := by
  have h5 := grade_five_surplus_of_reviewed_order ha ho (by decide)
  have sep := coeff_separated ho (q := 5) (by decide)
  have rk := treeSpace_rank_eq_of_separation ho (q := 5) (by decide) sep
  have cost := Reverse.backward_endpoint_count ha ho 5 4 (by decide) (by decide)
  have R : finrank K (treeSpace A 5)=11 := by omega
  have F : finrank K (zeroSpace A 5)=5 := by omega
  refine ⟨F,R,⟨?_,fun i hi => ((not_lt_of_ge (Fin.le_last i)) hi).elim⟩,?_⟩
  · intro bad
    have hz (i : Fin 16) (hi : 15 ≤ (i : ℕ)) : b i = 0 := by
      have e : i = Fin.last 15 := Fin.ext (by change (i : ℕ) = 15; have := i.isLt; omega)
      rwa [e]
    let len : 15≤16 := by decide
    exact (by decide : ¬(16≤15)) (order_eleven_at_least_sixteen
      (prefix_strict_lower ha len) (Reverse.prefix_hasOrder_of_suffix_zero ha ho len hz))
  · apply Reverse.odd_horizon_of_rank ha ho (q:=5) (by decide) (by decide)
    change finrank K (treeSpace A 5)+5=16
    omega

private theorem ten_no_separated (B : Matrix (Fin 10) (Fin 10) K)
    (ha : ∀ i j, i ≤ j → B i j = 0)
    (sep : ∀ a, coeffEval B 5 a ∈ zeroSpace B 5 → a = 0) : False := by
  have h5 := grade_five_surplus ha (PolySeparated.of_coeff sep)
  let V := (coeffEval B 5).range
  let F := zeroSpace B 5
  change 5 ≤ finrank K F at h5
  have dis : V ⊓ F = ⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    obtain ⟨hv,hf⟩ := Submodule.mem_inf.mp hv
    obtain ⟨a,rfl⟩ := hv
    rw [sep a hf,map_zero]
    exact (⊥ : Submodule K (Fin 10 → K)).zero_mem
  have inj : Function.Injective (coeffEval B 5) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a h
    exact sep a (h ▸ F.zero_mem)
  have rV : finrank K V=6 := (LinearMap.finrank_range_of_inj inj).trans (Module.finrank_fin_fun K)
  have sup := Submodule.finrank_sup_add_finrank_inf_eq V F
  have hi := Submodule.finrank_le (V ⊔ F)
  rw [dis,finrank_bot,add_zero,rV] at sup
  rw [Module.finrank_fin_fun K] at hi
  omega

/-- An actual positively visible late rooted column exists in every
native reviewed explicit order-eleven tableau. No dropped stages or
clock-distinctness assumption enters this part of the lower bound. -/
theorem order_eleven_live_positive_late_tap {s : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (ha : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 11 A b) :
    let hk : 10≤s := (by decide : 10≤16).trans (order_eleven_at_least_sixteen ha ho)
    ∃ v ∈ treeSpace A 5, prefixRestrict hk v = 0 ∧ ∃ m : Fin 5, tap A b (m.val+1) v ≠ 0 := by
  dsimp only
  classical
  by_contra h
  push Not at h
  exact ten_no_separated _ (prefix_strict_lower ha _) (prefixSeparated_of_all_taps_kill_late ha ho _ h)

end
end RKResearch.Certified.Graded.ERK11PaidPrefix
