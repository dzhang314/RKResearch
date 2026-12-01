module
public import ERK12WidthEighteenMinimumLiteralRawEightThirdOldQuietExit
public import ERK12WidthEighteenMinimumLiteralRawEightCut12ThirdOldPool
public import ERK12WidthEighteenMinimumLiteralRawEightQuietFreshShape
public import ERK12WidthEighteenMinimumLiteralRawEightStepTwoOutsideQuiet
public import ERK12WidthEighteenMinimumLiteralRawEightCut12NoStepTwo

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The step-two-outside cut-12 chart cannot reuse its third
measured clock at the original q/p pair. The full older pool
{12,l} and the absence of all early contributing donors are
independently paid. This cannot be used for the first two
measured clocks or numeric zero. -/
theorem actual_minimum_literal_raw_eight_cut12_third_old_outside_false
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    (outside : ¬primitiveBack A b 2≤minimumLiteralAllowedDual A b)
    {ix : Fin 3→Fin 18} (E : EarlyThreeLivingDonorRows A b ix) (cut : (ix 2).val=12)
    {l : Fin 18} (lPair : l∈originalRawEightLastPair) (reuse : nodes A l=nodes A (ix 2)) :
    False := by
  classical
  let d := literalRawEightSixthLast18
  let s := literalRawEightFifthLast18
  let r := rawEightReadR
  let q := rawEightReadQ
  let p := rawEightReadP
  let old := nodes A d
  let y := reflectedClock A
  have event : ix 2=d := Fin.ext cut
  have reuseD : nodes A l=old := reuse.trans (congrArg (nodes A) event)
  obtain ⟨T,nT,pay⟩ := actual_minimum_literal_raw_eight_cut12_fresh_scores strict ho f6 last axis raw E cut
  have first : 0<T.card := by rw [nT]; decide
  obtain ⟨x,xT⟩ := Finset.card_pos.mp first
  have second : 0<(T.erase x).card := by rw [Finset.card_erase_of_mem xT,nT]; decide
  obtain ⟨z,zT'⟩ := Finset.card_pos.mp second
  obtain ⟨zx,zT⟩ := Finset.mem_erase.mp zT'
  have freshNotOld (a : K) (aT : a∈T) : a≠old := by
    intro eq
    have dLive : b d≠0 := by rw [←event]; exact E.live 2
    have inside : d∈originalAllowedClockPool A b a :=
      mem_originalAllowedClockPool.mpr ⟨Or.inr dLive,eq.symm⟩
    exact (by decide : d∉originalRawEightFourNonunitTail) ((pay a aT).2.2.2 inside)
  have solve (x z : K) (xT : x∈T) (zT : z∈T) (nxz : x≠z)
      (quietX : ∀ w∈primitiveBack A b 3,originalAllowedBlockMass A b x w=0) :
      False := by
    obtain ⟨xOff,xB,_,xTail⟩ := pay x xT
    obtain ⟨zOff,zB,_,zTail⟩ := pay z zT
    obtain ⟨repeatPool,sClock,rClock,pairDifferent,hR⟩ :=
      actual_minimum_literal_raw_eight_quiet_fresh_pair_shape strict ho f6 last axis raw eight
        xOff xB xTail quietX
    have sDifferent : nodes A s≠old := fun eq=>freshNotOld x xT (sClock.symm.trans eq)
    have rDifferent : nodes A r≠old := fun eq=>freshNotOld x xT (rClock.symm.trans eq)
    obtain ⟨oldPool,oldB,oldOff,live⟩ :=
      actual_minimum_literal_raw_eight_cut12_third_old_full_pool strict ho f6 last axis raw eight
        E cut lPair reuseD sDifferent rDifferent pairDifferent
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
    have alignment := actual_minimum_literal_entire_raw_eight_alignment strict ho f6 last axis raw eight
    have prot := actual_minimum_literal_raw_eight_protected_of_alignment strict ho f6 last axis raw eight alignment
    have reads := original_raw_eight_four_tail_reads strict prot.terminal prot.terminalH
    obtain ⟨hTwo,gTwo,_,_,_⟩ := original_raw_eight_four_tail_flag_payment (A:=A) (b:=b)
    have quietOld : ∀ w∈primitiveBack A b 3,originalAllowedBlockMass A b old w=0 := by
      rcases original_raw_eight_last_pair_block_earns_mark reads zPair zOff zB prot.penHLive with h|g
      · exact actual_minimum_literal_raw_eight_other_paid_clock_blocks_zero strict ho f6 last axis raw eight
          hTwo h old (freshNotOld z zT).symm
      · exact actual_minimum_literal_raw_eight_other_paid_clock_blocks_zero strict ho f6 last axis raw eight
          gTwo g old (freshNotOld z zT).symm
    obtain ⟨_,_,off⟩ := actual_minimum_literal_axis_entire_raw_clock_support strict ho f6 last axis raw
    have denom (i : Fin 18) (after : d ≤ i) (notLast : i≠Fin.last 17) : b i*y i≠0 := by
      have active := live i after
      have prior : i≠t := fun e=>notLast (e.trans prot.lastPhysical)
      exact mul_ne_zero active (sub_ne_zero.mpr (off i prior active).1.symm)
    have s0 : b s*y s≠0 := denom s (by decide) (by decide)
    have r0 : b r*y r≠0 := denom r (by decide) (by decide)
    have q0 : b q*y q≠0 := denom q (by decide) (by decide)
    have p0 : b p*y p≠0 := denom p (by decide) (by decide)
    have rTap := (original_raw_eight_quiet_five_pool_necessary strict prot.terminal prot.terminalH
      r0 q0 p0 xOff xB xTail quietX).2.1
    have oldEarly (i : Fin 18) (allowed : i∈originalAllowedClockPool A b old) : (12:ℕ) ≤ i.val := by
      rw [oldPool] at allowed
      rcases Finset.mem_insert.mp allowed with eD|eL
      · rw [eD]
        decide
      · have el : i=l := Finset.mem_singleton.mp eL
        rw [el]
        have choices : l=q ∨ l=p := by
          simpa only [originalRawEightLastPair,Finset.mem_insert,Finset.mem_singleton] using lPair
        rcases choices with eq | eq <;> (rw [eq] <;> decide)
    exact original_raw_eight_third_old_quiet_exit strict prot.terminal prot.terminalH
      s0 r0 q0 p0 (freshNotOld x xT) oldOff xB oldB repeatPool oldEarly rTap hR prot.penHLive quietX quietOld
  rcases actual_minimum_literal_raw_eight_two_pools_some_quiet_of_step_two_outside
    strict ho f6 last axis raw eight outside zx with qx|qz
  · exact solve x z xT zT zx.symm qx
  · exact solve z x zT xT zx qz

/-- No original literal exact-eight cut 12 can reuse its actual
third measured clock at q or p. This only removes that named
earlier-class reuse, not cut 12 or cut 11 in general. -/
theorem actual_minimum_literal_raw_eight_cut12_third_old_false
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    {ix : Fin 3→Fin 18} (E : EarlyThreeLivingDonorRows A b ix) (cut : (ix 2).val=12)
    {l : Fin 18} (lPair : l∈originalRawEightLastPair) (reuse : nodes A l=nodes A (ix 2)) :
    False := by
  by_cases contain : primitiveBack A b 2≤minimumLiteralAllowedDual A b
  · exact actual_minimum_literal_raw_eight_cut12_no_step_two_false strict ho f6 last axis raw eight contain E cut
  · exact actual_minimum_literal_raw_eight_cut12_third_old_outside_false
      strict ho f6 last axis raw eight contain E cut lPair reuse

#print axioms actual_minimum_literal_raw_eight_cut12_third_old_outside_false
#print axioms actual_minimum_literal_raw_eight_cut12_third_old_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
