module
public import ERK12WidthEighteenMinimumLaggedFourEscape

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module RKCert.Endpoint.WeightedClock
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The four measured primitive steps suffice to pay the exact h
band and at least five distinct active h labels. No assumption
about the actual terminal axis is used here. -/
theorem actual_aligned_primitive_four_rank_band
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (first : firstSeed A b=0) (rankFour : finrank K (primitiveBack A b 4)=4) :
    (∀ n≤4,back A b n=weightedBand (reflectedClock A) (quadraticSeed A b) n) ∧
      5≤(weightedSites (reflectedClock A) (quadraticSeed A b)).card := by
  have exactRanks (n : ℕ) (hn : n≤4) :
      finrank K (back A b n)=n ∧ back A b n=primitiveBack A b n := by
    have agree := primitiveBack_interval strict ho n (4-n) (by omega)
    rw [show n+(4-n)=4 by omega,rankFour] at agree
    have low := back_finrank strict ho n (by omega)
    rw [first_dim_zero first,zero_add] at low
    have inc := back_le_primitiveBack (A:=A) (b:=b) n
    have cap := Submodule.finrank_mono inc
    exact ⟨by omega,Submodule.eq_of_le_of_finrank_le inc (by omega)⟩
  have band := (actual_paid_reverse_unit_ranks_form_h_band strict ho (by decide) first exactRanks).1
  have jump : finrank K (primitiveBack A b 4)=finrank K (primitiveBack A b 3)+1 := by
    rw [rankFour,←(exactRanks 3 (by decide)).2,(exactRanks 3 (by decide)).1]
  have escape := actual_primitive_four_unit_step_not_clock_invariant strict ho (by decide) jump
  refine ⟨band,?_⟩
  by_contra! few
  apply escape
  rw [←(exactRanks 4 (by decide)).2,band 4 (by decide),
    weightedBand_eq_range _ _ 4 (by omega)]
  rintro _ ⟨v,hv,rfl⟩
  exact weighted_range_clock (reflectedClock A) (quadraticSeed A b) hv

#print axioms actual_aligned_primitive_four_rank_band

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
