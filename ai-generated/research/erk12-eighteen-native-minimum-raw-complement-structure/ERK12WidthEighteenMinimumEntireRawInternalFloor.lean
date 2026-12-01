module
public import ERK12WidthEighteenMinimumRawCoordinateBudget

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- An entirely raw numerical minimum pure sextic needs at least
seven internal original zero weights. With only six, anchored
purity fills the entire diagonal-invariant physical raw mask, in
conflict with the true sextic clock escape. No terminal or alignment
premise is used, and the physical origin is not counted. -/
theorem actual_minimum_entire_raw_internal_floor
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (raw : zeroSpace A 6≤ghostSpace b) :
    7≤((physicalZeroSites b).erase 0).card := by
  classical
  let a := minimumInternalMaskWeights b
  have anchored := actual_anchored_raw_six_eq_internal_mask strict ho
  have inside : zeroSpace A 6≤ghostSpace a := by
    intro v hv
    have p : v∈zeroSpace A 6⊓ghostSpace b := Submodule.mem_inf.mpr ⟨hv,raw hv⟩
    rw [anchored] at p
    exact (Submodule.mem_inf.mp p).1
  have card : finrank K (ghostSpace a)=((physicalZeroSites b).erase 0).card := by
    change finrank K (ghostSpace (minimumInternalMaskWeights b))=_
    rw [finrank_ghostSpace_eq_card,minimum_internal_raw_mask_zero_sites]
  by_contra! few
  have eq : zeroSpace A 6=ghostSpace a :=
    Submodule.eq_of_le_of_finrank_le inside (by
      change finrank K (ghostSpace a)≤WidthPureRank A 6
      rw [card,f6]
      omega)
  have flat : WidthPureRank A 6≤WidthPureRank A 5+1 := by
    rw [f6,actual_width18_quintic_pure_rank_five strict ho]
  apply actual_flat_six_clock_escape strict ho flat
  rw [eq]
  rintro _ ⟨v,hv,rfl⟩
  apply mem_ghostSpace.mpr
  intro i
  rw [diag_apply,mul_left_comm,mem_ghostSpace.mp hv i,mul_zero]

#print axioms actual_minimum_entire_raw_internal_floor

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
