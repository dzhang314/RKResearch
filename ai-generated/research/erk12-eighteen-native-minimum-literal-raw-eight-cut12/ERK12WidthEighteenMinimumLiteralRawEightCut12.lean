module
public import ERK12WidthEighteenMinimumLiteralRawEightThirdOldQuietExit
public import ERK12WidthEighteenMinimumLiteralRawEightQuietFreshShape
public import ERK12WidthEighteenMinimumLiteralRawEightStepTwoOutsideQuiet
public import ERK12WidthEighteenMinimumLiteralRawEightCut12NoStepTwo

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse CardinalPair ERK12.ProtectedPools
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The complete original allowed pool of the third measured
nonzero living clock has no representative before that event.
This is not a claim about raw internal peers of the clock. The
physical origin is allowed even if raw, and its own clock is zero. -/
theorem original_third_measured_allowed_pool_after_event
    (strict : ∀ i j,i≤j → A i j=0)
    {ix : Fin 3→Fin 18} (E : EarlyThreeLivingDonorRows A b ix) :
    ∀ i∈originalAllowedClockPool A b (nodes A (ix 2)),ix 2 ≤ i := by
  intro i hi
  obtain ⟨allowed,same⟩ := mem_originalAllowedClockPool.mp hi
  apply le_of_not_gt
  intro before
  have c0 : nodes A (0:Fin 18)=0 := by
    simp [nodes,Matrix.mulVec,dotProduct,fun j=>strict 0 j (Fin.zero_le j)]
  rcases allowed with origin|live
  · have zero : nodes A (ix 2)=0 := same.symm.trans ((congrArg (nodes A) origin).trans c0)
    exact E.nonzero 2 zero
  · rcases E.paidPrefix i before live with zero|first|second
    · exact E.nonzero 2 (same.symm.trans zero)
    · exact (by decide : (0:Fin 3)≠2) (E.separate (first.symm.trans same))
    · exact (by decide : (1:Fin 3)≠2) (E.separate (second.symm.trans same))

variable [CharZero K]

/-- At cut 12 a genuine step-two row outside the allowed dual
selects a quiet fresh block. A different fresh block earns
the mark, so the already measured third clock is also quiet.
Its complete allowed pool begins at physical index 12, whether
or not its clock is repeated in q or p. The two quiet pools
contradict the exact four-late-donor identities. -/
theorem actual_minimum_literal_raw_eight_cut12_outside_false
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    (outside : ¬primitiveBack A b 2≤minimumLiteralAllowedDual A b)
    {ix : Fin 3→Fin 18} (E : EarlyThreeLivingDonorRows A b ix) (cut : (ix 2).val=12) :
    False := by
  classical
  let d := ix 2
  let s := literalRawEightFifthLast18
  let r := rawEightReadR
  let q := rawEightReadQ
  let p := rawEightReadP
  let old := nodes A d
  let y := reflectedClock A
  have dCut : d.val=12 := cut
  have alignment := actual_minimum_literal_entire_raw_eight_alignment strict ho f6 last axis raw eight
  have prot := actual_minimum_literal_raw_eight_protected_of_alignment strict ho f6 last axis raw eight alignment
  obtain ⟨_,_,off⟩ :=
    actual_minimum_literal_axis_entire_raw_clock_support strict ho f6 last axis raw
  have prior (i : Fin 18) (notLast : i≠Fin.last 17) : i≠t :=
    fun eq=>notLast (eq.trans prot.lastPhysical)
  have dNotLast : d≠Fin.last 17 := by
    intro eq
    rw [eq] at dCut
    exact (by decide : (Fin.last 17).val≠12) dCut
  have dLive : b d≠0 := E.live 2
  have dOff := off d (prior d dNotLast) dLive
  have oldOff : old≠1 := dOff.1
  have grid := actual_minimum_literal_axis_entire_raw_exact_grid strict ho f6 last axis raw
  have dScore : old∈originalOffUnitSignedScores A b :=
    (grid.2 old).mpr (by simpa only [originalLobattoClockD] using dOff.2)
  have oldB : originalAllowedBlockMass A b old b≠0 :=
    original_allowed_block_weight_ne_zero_of_offunit_score dScore
  have oldEarly (i : Fin 18) (allowed : i∈originalAllowedClockPool A b old) :
      (12:ℕ) ≤ i.val := by
    have h : d ≤ i := original_third_measured_allowed_pool_after_event strict E i allowed
    change d.val ≤ i.val at h
    rwa [dCut] at h
  have dIn : d∈originalAllowedClockPool A b old :=
    mem_originalAllowedClockPool.mpr ⟨Or.inr dLive,rfl⟩
  have dOutside : d∉originalRawEightFourNonunitTail := by
    intro h
    have e : d=(12:Fin 18) := Fin.ext dCut
    rw [e] at h
    exact (by decide : (12:Fin 18)∉originalRawEightFourNonunitTail) h
  have denom (i : Fin 18) (after : (12:ℕ) ≤ i.val) (notLast : i≠Fin.last 17) :
      b i*y i≠0 := by
    have live : b i≠0 := by
      intro zero
      have earlier := actual_entirely_raw_eight_all_zeros_before_third strict ho raw E eight i zero
      change i.val < d.val at earlier
      omega
    exact mul_ne_zero live (sub_ne_zero.mpr (off i (prior i notLast) live).1.symm)
  have s0 : b s*y s≠0 := denom s (by decide) (by decide)
  have r0 : b r*y r≠0 := denom r (by decide) (by decide)
  have q0 : b q*y q≠0 := denom q (by decide) (by decide)
  have p0 : b p*y p≠0 := denom p (by decide) (by decide)
  obtain ⟨T,nT,pay⟩ :=
    actual_minimum_literal_raw_eight_cut12_fresh_scores strict ho f6 last axis raw E cut
  have first : 0<T.card := by rw [nT]; decide
  obtain ⟨x,xT⟩ := Finset.card_pos.mp first
  have second : 0<(T.erase x).card := by rw [Finset.card_erase_of_mem xT,nT]; decide
  obtain ⟨z,zT'⟩ := Finset.card_pos.mp second
  obtain ⟨zx,zT⟩ := Finset.mem_erase.mp zT'
  have freshNotOld (a : K) (aT : a∈T) : a≠old := by
    intro eq
    have later := (pay a aT).2.2.2
    rw [eq] at later
    exact dOutside (later dIn)
  have reads := original_raw_eight_four_tail_reads strict prot.terminal prot.terminalH
  obtain ⟨hTwo,gTwo,_,_,_⟩ := original_raw_eight_four_tail_flag_payment (A:=A) (b:=b)
  have solve (x z : K) (xT : x∈T) (zT : z∈T) (nxz : x≠z)
      (quietX : ∀ w∈primitiveBack A b 3,originalAllowedBlockMass A b x w=0) :
      False := by
    obtain ⟨xOff,xB,_,xTail⟩ := pay x xT
    obtain ⟨zOff,zB,_,zTail⟩ := pay z zT
    obtain ⟨repeatPool,sClock,rClock,_,hR⟩ :=
      actual_minimum_literal_raw_eight_quiet_fresh_pair_shape strict ho f6 last axis raw eight
        xOff xB xTail quietX
    have zPair : originalAllowedClockPool A b z⊆originalRawEightLastPair := by
      intro i hi
      have mask := zTail hi
      change i∈insert s (insert r originalRawEightLastPair) at mask
      rcases Finset.mem_insert.mp mask with eS|rest
      · subst i
        exact False.elim (nxz (sClock.symm.trans (mem_originalAllowedClockPool.mp hi).2))
      · rcases Finset.mem_insert.mp rest with eR|pair
        · subst i
          exact False.elim (nxz (rClock.symm.trans (mem_originalAllowedClockPool.mp hi).2))
        · exact pair
    have quietOld : ∀ w∈primitiveBack A b 3,originalAllowedBlockMass A b old w=0 := by
      rcases original_raw_eight_last_pair_block_earns_mark reads zPair zOff zB prot.penHLive with h|g
      · exact actual_minimum_literal_raw_eight_other_paid_clock_blocks_zero strict ho f6 last axis raw eight
          hTwo h old (freshNotOld z zT).symm
      · exact actual_minimum_literal_raw_eight_other_paid_clock_blocks_zero strict ho f6 last axis raw eight
          gTwo g old (freshNotOld z zT).symm
    have rTap := (original_raw_eight_quiet_five_pool_necessary strict prot.terminal prot.terminalH
      r0 q0 p0 xOff xB xTail quietX).2.1
    exact original_raw_eight_third_old_quiet_exit strict prot.terminal prot.terminalH
      s0 r0 q0 p0 (freshNotOld x xT) oldOff xB oldB repeatPool oldEarly rTap hR prot.penHLive quietX quietOld
  rcases actual_minimum_literal_raw_eight_two_pools_some_quiet_of_step_two_outside
    strict ho f6 last axis raw eight outside zx with qx|qz
  · exact solve x z xT zT zx.symm qx
  · exact solve z x zT xT zx qz

/-- No literal exact-eight entirely-raw original tableau has
the third measured nonzero living clock at physical Fin18
index 12. In particular neither a forced earlier reuse label
nor a vanishing earlier-block compensation is a premise. -/
theorem actual_minimum_literal_raw_eight_cut12_false
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    {ix : Fin 3→Fin 18} (E : EarlyThreeLivingDonorRows A b ix) (cut : (ix 2).val=12) :
    False := by
  by_cases contain : primitiveBack A b 2≤minimumLiteralAllowedDual A b
  · exact actual_minimum_literal_raw_eight_cut12_no_step_two_false strict ho f6 last axis raw eight contain E cut
  · exact actual_minimum_literal_raw_eight_cut12_outside_false strict ho f6 last axis raw eight contain E cut

#print axioms original_third_measured_allowed_pool_after_event
#print axioms actual_minimum_literal_raw_eight_cut12_outside_false
#print axioms actual_minimum_literal_raw_eight_cut12_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
