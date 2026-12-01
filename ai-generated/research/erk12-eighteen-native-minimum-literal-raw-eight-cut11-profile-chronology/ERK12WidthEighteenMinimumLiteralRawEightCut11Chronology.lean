module
public import ERK12WidthEighteenMinimumLiteralRawEightCut11Census

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse CardinalPair
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- At cut eleven, the first two measured rows are physically
sorted, independently of the numerical order of their clocks.
Only the original allowed (origin or nonzero weight) coordinates
are described. Internal raw rows may carry arbitrary clocks. -/
structure RawEightCut11PaidChronology
    (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18 → K) (third : Fin 18) where
  first : Fin 18
  second : Fin 18
  orderFirst : first < second
  orderSecond : second < third
  firstLive : b first≠0
  secondLive : b second≠0
  thirdLive : b third≠0
  firstRoot : originalLobattoClockD (nodes A first)=0
  secondRoot : originalLobattoClockD (nodes A second)=0
  thirdRoot : originalLobattoClockD (nodes A third)=0
  firstSecond : nodes A first≠nodes A second
  firstThird : nodes A first≠nodes A third
  secondThird : nodes A second≠nodes A third
  beforeFirst : ∀ i < first,(i=0 ∨ b i≠0) → nodes A i=0
  beforeSecond : ∀ i < second,(i=0 ∨ b i≠0) → nodes A i=0 ∨ nodes A i=nodes A first
  beforeThird : ∀ i < third,(i=0 ∨ b i≠0) →
    nodes A i=0 ∨ nodes A i=nodes A first ∨ nodes A i=nodes A second

theorem actual_raw_eight_cut11_chronology
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    {ix : Fin 3 → Fin 18} (E : EarlyThreeLivingDonorRows A b ix) (cut : (ix 2).val=11) :
    Nonempty (RawEightCut11PaidChronology A b (ix 2)) := by
  classical
  have exactP := (actual_minimum_literal_raw_eight_cut11_prefix_exact strict ho raw eight E cut).1
  have c0 : nodes A (0:Fin 18)=0 := by
    simp [nodes,Matrix.mulVec,dotProduct,fun k=>strict 0 k (Fin.zero_le k)]
  have distinct {i j : Fin 3} (ne : i≠j) : ix i≠ix j :=
    fun h=>ne (E.separate (congrArg (nodes A) h))
  have early {i : Fin 3} (ne : i≠2) : ix i < ix 2 :=
    lt_of_le_of_ne (E.beforeThird i) (distinct ne)
  have prefixRows (i : Fin 18) (hi : i ≤ ix 2) (ai : i=0 ∨ b i≠0) :
      i=0 ∨ i=ix 0 ∨ i=ix 1 ∨ i=ix 2 := by
    have u := (exactP i hi).mp ai
    simpa only [Finset.mem_insert,Finset.mem_singleton] using u
  obtain ⟨_,_,support⟩ := actual_minimum_literal_axis_entire_raw_clock_support strict ho f6 last axis raw
  have terminal := actual_width_eighteen_last_active_eq_last strict ho last
  have root (q : Fin 3) : originalLobattoClockD (nodes A (ix q))=0 := by
    have ne : ix q≠t := by
      intro h
      have le := E.beforeThird q
      change (ix q).val≤(ix 2).val at le
      rw [h,terminal,cut] at le
      have v : (Fin.last 17).val=17 := rfl
      omega
    simpa only [originalLobattoClockD] using ((support (ix q) ne (E.live q)).2.resolve_left (E.nonzero q))
  have build (q r : Fin 3) (qr : q≠r) (q2 : q≠2) (r2 : r≠2)
      (seq : ix q < ix r)
      (paid : ∀ i : Fin 18,i ≤ ix 2 → (i=0 ∨ b i≠0) →
        i=0 ∨ i=ix q ∨ i=ix r ∨ i=ix 2) :
      RawEightCut11PaidChronology A b (ix 2) := by
    refine ⟨ix q,ix r,seq,early r2,E.live q,E.live r,E.live 2,root q,root r,root 2,
      fun e=>qr (E.separate e),fun e=>q2 (E.separate e),fun e=>r2 (E.separate e),?_,?_,?_⟩
    · intro i hi a
      rcases paid i (hi.le.trans (E.beforeThird q)) a with e|e|e|e
      · rwa [e]
      · exact ((not_lt_of_ge e.ge) hi).elim
      · exact ((not_lt_of_ge (seq.le.trans e.ge)) hi).elim
      · exact ((not_lt_of_ge ((E.beforeThird q).trans e.ge)) hi).elim
    · intro i hi a
      rcases paid i (hi.le.trans (E.beforeThird r)) a with e|e|e|e
      · exact Or.inl (by simpa only [e] using c0)
      · exact Or.inr (congrArg (nodes A) e)
      · exact ((not_lt_of_ge e.ge) hi).elim
      · exact ((not_lt_of_ge ((E.beforeThird r).trans e.ge)) hi).elim
    · intro i hi a
      rcases paid i hi.le a with e|e|e|e
      · exact Or.inl (by simpa only [e] using c0)
      · exact Or.inr (Or.inl (congrArg (nodes A) e))
      · exact Or.inr (Or.inr (congrArg (nodes A) e))
      · exact ((not_lt_of_ge e.ge) hi).elim
  rcases lt_or_gt_of_ne (distinct (show (0:Fin 3)≠1 by decide)) with h|h
  · exact ⟨build 0 1 (by decide) (by decide) (by decide) h prefixRows⟩
  · refine ⟨build 1 0 (by decide) (by decide) (by decide) h ?_⟩
    intro i hi a
    rcases prefixRows i hi a with s|s|s|s
    · exact Or.inl s
    · exact Or.inr (Or.inr (Or.inl s))
    · exact Or.inr (Or.inl s)
    · exact Or.inr (Or.inr (Or.inr s))

#print axioms actual_raw_eight_cut11_chronology

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
