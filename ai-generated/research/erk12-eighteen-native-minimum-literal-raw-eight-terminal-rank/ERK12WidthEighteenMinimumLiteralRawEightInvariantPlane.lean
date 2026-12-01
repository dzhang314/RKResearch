module
public import ERK12WidthEighteenMinimumLiteralRawEightTerminalRankCap
public import ERK12WidthEighteenMinimumLiteralRawEightFullMultiplier
public import RKCert.ReviewedNative.ReverseClockGain

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The exact rank-five fourth primitive flag is the full actual
E6 annihilator in the original literal exact-eight raw chart. -/
theorem actual_minimum_literal_raw_eight_primitive_four_annihilator
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8) :
    primitiveBack A b 4=annih (treeSpace A 6) := by
  have p := actual_minimum_literal_entire_raw_eight_primitive_rank_five strict ho f6 last axis raw eight
  have d := finrank_annih (treeSpace A 6)
  rw [Fintype.card_fin] at d
  change WidthTreeRank A 6+finrank K (annih (treeSpace A 6))=18 at d
  rw [(actual_width_eighteen_frame strict ho).numerical6,f6] at d
  exact Submodule.eq_of_le_of_finrank_le (primitiveBack_annih ho 6 4 (by decide)) (by omega)

/-- Every genuinely clock-invariant subspace of the actual E6
annihilator has rank at most three. The Hermite block payment
uses all ordinary order tests, not a selected previous cut or
a placement of any visible marked clock. -/
theorem actual_minimum_literal_raw_eight_invariant_annihilator_rank_le_three
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    (U : Submodule K (Fin 18→K)) (inc : U≤annih (treeSpace A 6))
    (stable : U.map (diag (reflectedClock A))≤U) :
    finrank K U≤3 := by
  let y := reflectedClock A
  let Z := primitiveBack A b 5
  have hfour := actual_minimum_literal_raw_eight_primitive_four_annihilator strict ho f6 last axis raw eight
  have cap := actual_minimum_literal_raw_eight_primitive_five_rank_cap strict ho f6 last axis raw eight
  have u4 : U≤primitiveBack A b 4 := by rwa [hfour]
  have mask : MaskInvariant y U := clock_mask_invariant (fun _ hv=>stable (Submodule.mem_map_of_mem hv))
  have mass (v : Fin 18→K) (hv : v∈U) : ∑ i,v i=0 := by
    have e := mem_annih.mp (inc hv) _ (one_mem_treeSpace A 6)
    simpa only [row_apply,dotProduct,Pi.one_apply,mul_one] using e
  have count := reverse_failed_clock_blocks ho U mask mass (r:=3) (by decide)
  have gain := ordered_hermite_outgoing Fin.revPerm (mat A.transpose) (causal_transpose strict)
    y b U Z mask
    (u4.trans (adjointFlag_le_succ (monomialCredit A b) 4))
    (fun _ h=>adjointFlag_transpose (monomialCredit A b) 4 (Submodule.mem_map_of_mem (u4 h)))
    3 count (fun P dP=>reverse_primitive_next 4 P (by omega))
  change finrank K U+3≤finrank K (primitiveBack A b 5) at gain
  omega

#print axioms actual_minimum_literal_raw_eight_primitive_four_annihilator
#print axioms actual_minimum_literal_raw_eight_invariant_annihilator_rank_le_three

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
