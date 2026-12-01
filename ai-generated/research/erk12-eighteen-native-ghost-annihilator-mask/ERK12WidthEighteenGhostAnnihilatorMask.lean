module
public import ERK12WidthEighteenRawRankGeneral

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] {s : ℕ}

theorem ghost_axis_mask_fixes_raw {a v : Fin s→K} (raw : v∈ghostSpace a) :
    diag (ghostIndicator a) v=v := by
  classical
  rw [ghostIndicator_row]
  funext i
  by_cases yes : a i=0
  · simp [ghostRestrictRow,yes]
  · have zero := (mul_eq_zero.mp (mem_ghostSpace.mp raw i)).resolve_left yes
    simp [ghostRestrictRow,yes,zero]

theorem ghost_axis_mask_image_is_raw (a v : Fin s→K) :
    diag (ghostIndicator a) v∈ghostSpace a := by
  classical
  apply mem_ghostSpace.mpr
  intro i
  rw [ghostIndicator_row]
  by_cases raw : a i=0 <;> simp [raw,ghostRestrictRow]

/-- Exact generic ghost mask of a physical dual. This does not
change the tableau or assert an independently shortened order. -/
theorem ghost_inf_eq_masked_annihilator (a : Fin s→K) (V : Submodule K (Fin s→K)) :
    ghostSpace a⊓V=ghostSpace a⊓annih ((annih V).map (diag (ghostIndicator a))) := by
  let R := (annih V).map (diag (ghostIndicator a))
  ext v
  simp only [Submodule.mem_inf]
  constructor
  · rintro ⟨raw,inV⟩
    refine ⟨raw,mem_annih.mpr ?_⟩
    rintro _ ⟨w,hw,rfl⟩
    rw [row_apply,dotProduct_comm,←row_apply,row_diag,ghost_axis_mask_fixes_raw raw]
    exact mem_annih.mp hw _ inV
  · rintro ⟨raw,inR⟩
    refine ⟨raw,?_⟩
    rw [←annih_annih V]
    apply mem_annih.mpr
    intro w hw
    have val := mem_annih.mp inR _ (show diag (ghostIndicator a) w∈R from
      Submodule.mem_map_of_mem hw)
    rwa [←row_diag,ghost_axis_mask_fixes_raw raw] at val

/-- Complete physical ghost-coordinate rank account for any subspace. -/
theorem ghost_inf_masked_annihilator_rank (a : Fin s→K) (V : Submodule K (Fin s→K)) :
    finrank K (ghostSpace a⊓V : Submodule K (Fin s→K))+
      finrank K ((annih V).map (diag (ghostIndicator a)))=finrank K (ghostSpace a) := by
  let R := (annih V).map (diag (ghostIndicator a))
  have raw : R≤ghostSpace a := by
    rintro _ ⟨w,_,rfl⟩
    exact ghost_axis_mask_image_is_raw a w
  rw [ghost_inf_eq_masked_annihilator]
  exact finrank_ghost_restricted_annihilator raw

#print axioms ghost_inf_eq_masked_annihilator
#print axioms ghost_inf_masked_annihilator_rank

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
