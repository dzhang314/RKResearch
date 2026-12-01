module
public import ERK12WidthEighteenMinimumLiteralRawEightCut12Fresh
public import ERK12WidthEighteenMinimumLiteralRawEightNoStepTwoBlocks

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The actual cut-12 original exact-eight chart is impossible if
primitive step two lies entirely in the allowed dual. The other
cut-12 branch has at least one primitive step-two row outside
that dual and is not excluded here. -/
theorem actual_minimum_literal_raw_eight_cut12_no_step_two_false
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    (contain : primitiveBack A b 2≤minimumLiteralAllowedDual A b)
    {ix : Fin 3→Fin 18} (E : EarlyThreeLivingDonorRows A b ix)
    (cut : (ix 2).val=12) :
    False := by
  obtain ⟨T,dim,pay⟩ := actual_minimum_literal_raw_eight_cut12_fresh_scores strict ho f6 last axis raw E cut
  have stable := actual_minimum_literal_raw_allowed_dual_invariant strict ho f6 last axis raw
  have alignment := actual_minimum_literal_entire_raw_eight_alignment strict ho f6 last axis raw eight
  have prot := actual_minimum_literal_raw_eight_protected_of_alignment strict ho f6 last axis raw eight alignment
  have reads := original_raw_eight_four_tail_reads strict prot.terminal prot.terminalH
  obtain ⟨hTwo,gTwo,_,_,_⟩ := original_raw_eight_four_tail_flag_payment (A:=A) (b:=b)
  have cannotPair (x : K) (hx : x∈T) :
      ¬originalAllowedClockPool A b x⊆originalRawEightLastPair := by
    intro confined
    rcases original_raw_eight_last_pair_block_earns_mark reads confined
      (pay x hx).1 (pay x hx).2.1 prot.penHLive with markH | markG
    · exact markH (original_allowed_dual_block_mass_zero stable x (contain hTwo))
    · exact markG (original_allowed_dual_block_mass_zero stable x (contain gTwo))
  obtain ⟨x,hx,z,hz,ne,_,rIn,zTail⟩ := original_raw_eight_fresh_blocks_need_s_and_r T dim
    (fun x hx=>(pay x hx).2.2.2) cannotPair
  exact actual_minimum_literal_raw_eight_two_fresh_no_step_two_false strict ho f6 last axis raw eight
    contain ne (pay x hx).1 (pay z hz).1 (pay x hx).2.2.2 zTail rIn (pay x hx).2.1 (pay z hz).2.1

#print axioms actual_minimum_literal_raw_eight_cut12_no_step_two_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
