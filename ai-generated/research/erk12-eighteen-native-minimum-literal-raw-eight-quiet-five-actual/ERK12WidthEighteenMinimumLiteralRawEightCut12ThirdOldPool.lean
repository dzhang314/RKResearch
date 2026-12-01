module
public import ERK12WidthEighteenMinimumLiteralRawEightCut12Fresh

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse CardinalPair
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

abbrev literalRawEightSixthLast18 : Fin 18 := 12

/-- If the late reused clock is exactly the actual third measured
clock, the complete old pool consists of that original row 12
and its one q/p reuse. The initial prefix and possible raw origin
are explicitly excluded. Every actual row at or after index 12
is living by the exact-eight donor-kernel argument. Earlier-class
reuse at zero or at the first two measured clocks is not covered. -/
theorem actual_minimum_literal_raw_eight_cut12_third_old_full_pool
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    {ix : Fin 3→Fin 18} (E : EarlyThreeLivingDonorRows A b ix) (cut : (ix 2).val=12)
    {l : Fin 18} (lPair : l∈originalRawEightLastPair)
    (reuse : nodes A l=nodes A literalRawEightSixthLast18)
    (sDifferent : nodes A literalRawEightFifthLast18≠nodes A literalRawEightSixthLast18)
    (rDifferent : nodes A literalRawEightFourthLast18≠nodes A literalRawEightSixthLast18)
    (pairDifferent : nodes A literalRawEightThirdLast18≠nodes A penultimate18) :
    originalAllowedClockPool A b (nodes A literalRawEightSixthLast18)=
        {literalRawEightSixthLast18,l} ∧
      originalAllowedBlockMass A b (nodes A literalRawEightSixthLast18) b≠0 ∧
      nodes A literalRawEightSixthLast18≠1 ∧
      ∀ i : Fin 18,literalRawEightSixthLast18 ≤ i → b i≠0 := by
  classical
  let d := literalRawEightSixthLast18
  let s := literalRawEightFifthLast18
  let r := literalRawEightFourthLast18
  let q := literalRawEightThirdLast18
  let p := penultimate18
  let X := nodes A d
  have event : ix 2=d := Fin.ext cut
  have live (i : Fin 18) (atOrAfter : d ≤ i) : b i≠0 := by
    intro bi
    have before := actual_entirely_raw_eight_all_zeros_before_third strict ho raw E eight i bi
    rw [event] at before
    exact (not_lt_of_ge atOrAfter) before
  have choices : l=q ∨ l=p := by
    simpa only [originalRawEightLastPair,Finset.mem_insert,Finset.mem_singleton] using lPair
  have ld : d ≤ l := by
    rcases choices with eq|eq <;> (rw [eq] <;> decide)
  have physical := actual_width_eighteen_last_active_eq_last strict ho last
  obtain ⟨one,_,off⟩ := actual_minimum_literal_axis_entire_raw_clock_support strict ho f6 last axis raw
  have terminal : nodes A (Fin.last 17)=1 := by
    rw [←physical]
    exact one
  have dPrior : d≠t := fun eq=>(by decide : d≠Fin.last 17) (eq.trans physical)
  have dOff : X≠1 := (off d dPrior (live d le_rfl)).1
  have grid := actual_minimum_literal_axis_entire_raw_exact_grid strict ho f6 last axis raw
  have score : X∈originalOffUnitSignedScores A b :=
    (grid.2 X).mpr (by simpa only [originalLobattoClockD] using (off d dPrior (live d le_rfl)).2)
  have X0 : X≠0 := by
    intro eq
    exact E.nonzero 2 ((congrArg (nodes A) event).trans eq)
  have c0 : nodes A (0:Fin 18)=0 := by
    simp [nodes,Matrix.mulVec,dotProduct,fun j=>strict 0 j (Fin.zero_le j)]
  have noEarlier (i : Fin 18) (earlier : i < d) (allowed : i=0 ∨ b i≠0) :
      nodes A i≠X := by
    intro eq
    rcases allowed with origin|bi
    · subst i
      exact X0 (eq.symm.trans c0)
    · have atEvent : i < ix 2 := by rwa [event]
      rcases E.paidPrefix i atEvent bi with zero|first|second
      · exact X0 (eq.symm.trans zero)
      · have qx : nodes A (ix 0)=nodes A (ix 2) :=
          first.symm.trans (eq.trans (congrArg (nodes A) event).symm)
        exact (by decide : (0:Fin 3)≠2) (E.separate qx)
      · have qx : nodes A (ix 1)=nodes A (ix 2) :=
          second.symm.trans (eq.trans (congrArg (nodes A) event).symm)
        exact (by decide : (1:Fin 3)≠2) (E.separate qx)
  have both : originalAllowedClockPool A b X={d,l} := by
    ext i
    constructor
    · intro inPool
      obtain ⟨allowed,e⟩ := mem_originalAllowedClockPool.mp inPool
      by_cases early : i < d
      · exact False.elim (noEarlier i early allowed e)
      by_cases atD : i=d
      · exact Finset.mem_insert.mpr (Or.inl atD)
      have after : d < i := lt_of_le_of_ne (le_of_not_gt early) (Ne.symm atD)
      have atNum : i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 := by
        change (12:ℕ) < i.val at after
        have := i.isLt
        omega
      have out : i=l := by
        rcases atNum with atS|atR|atQ|atP|atT
        · have eS : i=s := Fin.ext atS
          exact False.elim (sDifferent ((congrArg (nodes A) eS).symm.trans e))
        · have eR : i=r := Fin.ext atR
          exact False.elim (rDifferent ((congrArg (nodes A) eR).symm.trans e))
        · have eQ : i=q := Fin.ext atQ
          rcases choices with lQ|lP
          · exact eQ.trans lQ.symm
          · have qt : nodes A q=X := (congrArg (nodes A) eQ).symm.trans e
            have pt : nodes A p=X := (congrArg (nodes A) lP).symm.trans reuse
            exact False.elim (pairDifferent (qt.trans pt.symm))
        · have eP : i=p := Fin.ext atP
          rcases choices with lQ|lP
          · have pt : nodes A p=X := (congrArg (nodes A) eP).symm.trans e
            have qt : nodes A q=X := (congrArg (nodes A) lQ).symm.trans reuse
            exact False.elim (pairDifferent (qt.trans pt.symm))
          · exact eP.trans lP.symm
        · have eT : i=Fin.last 17 := Fin.ext atT
          exact False.elim (dOff (e.symm.trans ((congrArg (nodes A) eT).trans terminal)))
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr out))
    · intro inPair
      rcases Finset.mem_insert.mp inPair with atD|atL
      · subst i
        exact mem_originalAllowedClockPool.mpr ⟨Or.inr (live d le_rfl),rfl⟩
      · have e : i=l := Finset.mem_singleton.mp atL
        subst i
        exact mem_originalAllowedClockPool.mpr ⟨Or.inr (live l ld),reuse⟩
  exact ⟨both,original_allowed_block_weight_ne_zero_of_offunit_score score,dOff,live⟩

#print axioms actual_minimum_literal_raw_eight_cut12_third_old_full_pool

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
