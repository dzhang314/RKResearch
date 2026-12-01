module
public import ERK12WidthEighteenMinimumLiteralRawEightCut13Census

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- At cut 13, exactly two genuinely new nonunit scores need the
last three nonunit slots. If the fourth-last row reuses an older
clock, the two subsequent nonunit rows are actual singletons.
Otherwise two fresh blocks pay the mark and compensation exit.
Neither branch reads the mass of an older block at the tail. -/
theorem actual_minimum_literal_raw_eight_cut13_false
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    {ix : Fin 3→Fin 18} (E : EarlyThreeLivingDonorRows A b ix) (cut : (ix 2).val=13) :
    False := by
  let r := literalRawEightFourthLast18
  obtain ⟨T,dim,pay⟩ := actual_minimum_literal_raw_eight_cut13_fresh_scores strict ho f6 last axis raw E cut
  rcases original_raw_eight_two_fresh_late_pools_split T dim
    (fun x hx=>(pay x hx).2.2.1) (fun x hx=>(pay x hx).2.2.2) with pair | fresh
  · exact actual_minimum_literal_raw_eight_two_late_allowed_singletons_false
      strict ho f6 last axis raw eight pair.1 pair.2
  · obtain ⟨rT,a,aT,different,aTail⟩ := fresh
    obtain ⟨aOff,aWeight,_,_⟩ := pay a aT
    obtain ⟨rOff,rWeight,_,rTail⟩ := pay (nodes A r) rT
    have alignment := actual_minimum_literal_entire_raw_eight_alignment strict ho f6 last axis raw eight
    have P := actual_minimum_literal_raw_eight_protected_of_alignment strict ho f6 last axis raw eight alignment
    have R := original_raw_eight_four_tail_reads strict P.terminal P.terminalH
    have marked := original_raw_eight_last_pair_block_earns_mark R aTail aOff aWeight P.penHLive
    obtain ⟨hTwo,gTwo,gThree,jThree,kThree⟩ := original_raw_eight_four_tail_flag_payment (A:=A) (b:=b)
    have quiet : ∀ w∈primitiveBack A b 3,originalAllowedBlockMass A b (nodes A r) w=0 := by
      rcases marked with h | g
      · exact actual_minimum_literal_raw_eight_other_paid_clock_blocks_zero
          strict ho f6 last axis raw eight hTwo h _ different.symm
      · exact actual_minimum_literal_raw_eight_other_paid_clock_blocks_zero
          strict ho f6 last axis raw eight gTwo g _ different.symm
    obtain ⟨_,_,_,_,late⟩ :=
      actual_minimum_literal_entirely_raw_eight_timing_band strict ho f6 last axis raw eight
    have inBlock : r∈originalAllowedClockPool A b (nodes A r) :=
      mem_originalAllowedClockPool.mpr ⟨Or.inr (late r (by decide)),rfl⟩
    exact original_raw_eight_fourthlast_block_compensation_false R rTail inBlock rOff rWeight P.penHLive
      (quiet _ gThree) (quiet _ jThree) (quiet _ kThree)

theorem actual_minimum_literal_entirely_raw_eight_timing_without_cuts13_14
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8) :
    ∃ ix : Fin 3→Fin 18,EarlyThreeLivingDonorRows A b ix ∧
      (11:ℕ) ≤ (ix 2).val ∧ (ix 2).val ≤ 12 ∧
      ∀ i : Fin 18,(14:ℕ) ≤ i.val → b i≠0 := by
  obtain ⟨ix,E,lo,hi,late⟩ :=
    actual_minimum_literal_entirely_raw_eight_timing_without_cut14 strict ho f6 last axis raw eight
  have off : (ix 2).val≠13 :=
    actual_minimum_literal_raw_eight_cut13_false strict ho f6 last axis raw eight E
  exact ⟨ix,E,lo,by omega,late⟩

#print axioms actual_minimum_literal_raw_eight_cut13_false
#print axioms actual_minimum_literal_entirely_raw_eight_timing_without_cuts13_14

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
