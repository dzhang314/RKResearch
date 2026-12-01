module
public import ERK12WidthEighteenMinimumLiteralRawEightCut11Census

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Removing the physical slot w=12 from a genuine five-tail
pool is allowed only when that slot is actually absent. -/
theorem original_raw_eight_five_to_four_tail
    {x : K} (tail : originalAllowedClockPool A b x⊆originalRawEightFiveNonunitTail)
    (absent : (12:Fin 18)∉originalAllowedClockPool A b x) :
    originalAllowedClockPool A b x⊆originalRawEightFourNonunitTail := by
  intro i hi
  have mem := tail hi
  change i∈insert (12:Fin 18) originalRawEightFourNonunitTail at mem
  rcases Finset.mem_insert.mp mem with e|m
  · subst i
    exact False.elim (absent hi)
  · exact m

theorem original_raw_eight_five_tail_lower
    {i : Fin 18} (h : i∈originalRawEightFiveNonunitTail) : (12:ℕ) ≤ i.val := by
  change i∈insert (12:Fin 18) originalRawEightFourNonunitTail at h
  rcases Finset.mem_insert.mp h with e|m
  · rw [e]
    decide
  · change i∈({literalRawEightFifthLast18,rawEightReadR,rawEightReadQ,rawEightReadP}:Finset (Fin 18)) at m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with e|e|e|e <;> (rw [e] <;> decide)

/-- All original nonterminal donors at or after the third
measured row at cut 11 have nonzero b times reflected clock. -/
theorem actual_minimum_literal_raw_eight_cut11_nonunit_denominator
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    {ix : Fin 3→Fin 18} (E : EarlyThreeLivingDonorRows A b ix) (cut : (ix 2).val=11)
    (i : Fin 18) (after : (11:ℕ) ≤ i.val) (notLast : i≠Fin.last 17) :
    b i*reflectedClock A i≠0 := by
  obtain ⟨_,live⟩ := actual_minimum_literal_raw_eight_cut11_prefix_exact strict ho raw eight E cut
  have read : ix 2 ≤ i := by
    change (ix 2).val ≤ i.val
    rwa [cut]
  have bi := live i read
  have atEnd := actual_width_eighteen_last_active_eq_last strict ho last
  have prior : i≠t := fun eq=>notLast (eq.trans atEnd)
  obtain ⟨_,_,off⟩ := actual_minimum_literal_axis_entire_raw_clock_support strict ho f6 last axis raw
  exact mul_ne_zero bi (sub_ne_zero.mpr (off i prior bi).1.symm)

/-- The two actual new nonunit pools cannot both be quiet at
cut 11. At least one avoids physical w=12 and is the checked
quiet {s,r} shape. Every actual member of the other still
starts at or after 12, so the same checked quiet-pool
scalar exit applies to it, including all five late slots. -/
theorem actual_minimum_literal_raw_eight_cut11_two_fresh_not_both_quiet
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    {ix : Fin 3→Fin 18} (E : EarlyThreeLivingDonorRows A b ix) (cut : (ix 2).val=11)
    {x z : K} (xz : x≠z) (xOff : x≠1) (zOff : z≠1)
    (xB : originalAllowedBlockMass A b x b≠0) (zB : originalAllowedBlockMass A b z b≠0)
    (xTail : originalAllowedClockPool A b x⊆originalRawEightFiveNonunitTail)
    (zTail : originalAllowedClockPool A b z⊆originalRawEightFiveNonunitTail)
    (xQuiet : ∀ v∈primitiveBack A b 3,originalAllowedBlockMass A b x v=0)
    (zQuiet : ∀ v∈primitiveBack A b 3,originalAllowedBlockMass A b z v=0) : False := by
  classical
  let d := actual_minimum_literal_raw_eight_cut11_nonunit_denominator strict ho f6 last axis raw eight E cut
  have s0 := d literalRawEightFifthLast18 (by decide) (by decide)
  have r0 := d rawEightReadR (by decide) (by decide)
  have q0 := d rawEightReadQ (by decide) (by decide)
  have p0 := d rawEightReadP (by decide) (by decide)
  have alignment := actual_minimum_literal_entire_raw_eight_alignment strict ho f6 last axis raw eight
  have prot := actual_minimum_literal_raw_eight_protected_of_alignment strict ho f6 last axis raw eight alignment
  have solve (a old : K) (different : a≠old) (aOff : a≠1) (oldOff : old≠1)
      (aB : originalAllowedBlockMass A b a b≠0) (oldB : originalAllowedBlockMass A b old b≠0)
      (four : originalAllowedClockPool A b a⊆originalRawEightFourNonunitTail)
      (five : originalAllowedClockPool A b old⊆originalRawEightFiveNonunitTail)
      (aQuiet : ∀ v∈primitiveBack A b 3,originalAllowedBlockMass A b a v=0)
      (oldQuiet : ∀ v∈primitiveBack A b 3,originalAllowedBlockMass A b old v=0) :
      False := by
    obtain ⟨repeatPool,_,_,_,hR⟩ :=
      actual_minimum_literal_raw_eight_quiet_fresh_pair_shape strict ho f6 last axis raw eight
        aOff aB four aQuiet
    have rTap := (original_raw_eight_quiet_five_pool_necessary strict prot.terminal prot.terminalH
      r0 q0 p0 aOff aB four aQuiet).2.1
    exact original_raw_eight_third_old_quiet_exit strict prot.terminal prot.terminalH
      s0 r0 q0 p0 different oldOff aB oldB repeatPool
      (fun _ hi=>original_raw_eight_five_tail_lower (five hi))
      rTap hR prot.penHLive aQuiet oldQuiet
  by_cases wX : (12:Fin 18)∈originalAllowedClockPool A b x
  · have wZ : (12:Fin 18)∉originalAllowedClockPool A b z := by
      intro hz
      exact xz ((mem_originalAllowedClockPool.mp wX).2.symm.trans (mem_originalAllowedClockPool.mp hz).2)
    exact solve z x xz.symm zOff xOff zB xB
      (original_raw_eight_five_to_four_tail zTail wZ) xTail zQuiet xQuiet
  · exact solve x z xz xOff zOff xB zB
      (original_raw_eight_five_to_four_tail xTail wX) zTail xQuiet zQuiet

/-- With no step-two mark outside the allowed dual, the actual
cut-11 fresh pools cannot both avoid row 12. This does not
treat the candidate fresh block at row 12 as a four-tail pool. -/
theorem actual_minimum_literal_raw_eight_cut11_no_step_two_requires_w
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    (contain : primitiveBack A b 2≤minimumLiteralAllowedDual A b)
    (T : Finset K) (dim : T.card=2)
    (pay : ∀ x∈T,x≠1 ∧ originalAllowedBlockMass A b x b≠0 ∧
      (originalAllowedClockPool A b x).Nonempty ∧
      originalAllowedClockPool A b x⊆originalRawEightFiveNonunitTail) :
    ∃ x∈T,(12:Fin 18)∈originalAllowedClockPool A b x := by
  classical
  by_contra none
  have four (x : K) (hx : x∈T) :
      originalAllowedClockPool A b x⊆originalRawEightFourNonunitTail :=
    original_raw_eight_five_to_four_tail (pay x hx).2.2.2 (fun h=>none ⟨x,hx,h⟩)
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
  obtain ⟨x,hx,z,hz,ne,_,rIn,zTail⟩ := original_raw_eight_fresh_blocks_need_s_and_r T dim four cannotPair
  exact actual_minimum_literal_raw_eight_two_fresh_no_step_two_false strict ho f6 last axis raw eight
    contain ne (pay x hx).1 (pay z hz).1 (four x hx) zTail rIn (pay x hx).2.1 (pay z hz).2.1

#print axioms actual_minimum_literal_raw_eight_cut11_nonunit_denominator
#print axioms actual_minimum_literal_raw_eight_cut11_two_fresh_not_both_quiet
#print axioms actual_minimum_literal_raw_eight_cut11_no_step_two_requires_w

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
