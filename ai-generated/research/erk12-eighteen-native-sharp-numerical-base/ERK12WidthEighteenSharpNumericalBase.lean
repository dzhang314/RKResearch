module
public import ERK12WidthEighteenSpillSpread
import Mathlib.Tactic.Abel

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Genuine original numerical grade-six base before the one
extra pure direction. The clock polynomial and pure coordinates
are not quotiented, and are independent by actual midpoint probes. -/
abbrev sharpNumericalBase (A : Matrix (Fin 18) (Fin 18) K) : Submodule K (Fin 18 → K) :=
  (coeffEval A 6).range ⊔ sharpForwardClockSpread A

theorem actual_sharp_numerical_base_exact
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7) :
    sharpNumericalBase A ≤ treeSpace A 6 ∧ finrank K (sharpNumericalBase A)=13 ∧
      (sharpNumericalBase A ⊓ zeroSpace A 6 : Submodule K (Fin 18→K))=sharpForwardClockSpread A := by
  let V := (coeffEval A 6).range
  let S := sharpForwardClockSpread A
  let F := zeroSpace A 6
  have inc := sharpForwardClockSpread_le A
  have sep := explicit_coeff_separated strict ho (q:=6) (by decide)
  have hin : Function.Injective (coeffEval A 6) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    exact sep a (ha ▸ F.zero_mem)
  have rV : finrank K V=7 := by
    change finrank K (coeffEval A 6).range=7
    rw [LinearMap.finrank_range_of_inj hin,Module.finrank_fin_fun]
  have dis : V ⊓ S=⊥ := by
    apply bot_unique
    rintro _ ⟨⟨a,rfl⟩,hv⟩
    rw [sep a (inc hv),map_zero]
    exact (⊥ : Submodule K (Fin 18→K)).zero_mem
  have sr := (actual_sharp_spill_spread_frame strict ho f6).1
  change finrank K S=6 at sr
  have dim := Submodule.finrank_sup_add_finrank_inf_eq V S
  rw [dis,finrank_bot,add_zero,rV] at dim
  refine ⟨?_,by change finrank K (V ⊔ S : Submodule K (Fin 18→K))=13; omega,?_⟩
  · rw [treeSpace_coeff_sup ho (by decide : 6+1 ≤ 12)]
    exact sup_le_sup_left inc _
  · apply le_antisymm ?_ (le_inf le_sup_right inc)
    intro v hv
    rcases Submodule.mem_inf.mp hv with ⟨base,pure⟩
    obtain ⟨u,⟨a,rfl⟩,s,hs,rep⟩ := Submodule.mem_sup.mp base
    have f : coeffEval A 6 a ∈ F := by
      have e := F.sub_mem pure (inc hs)
      rw [←rep,add_sub_cancel_right] at e
      exact e
    rw [sep a f,map_zero,zero_add] at rep
    rwa [←rep]

#print axioms actual_sharp_numerical_base_exact
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
