module
public import ERK12WidthEighteenMinimumEntireRawOffAxisEight
import Mathlib.Order.Interval.Finset.Fin

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse ERK12.ProtectedPools
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Before and at the third true nonzero living label, at most
four possible living labels have appeared. Any remaining scheduled
label must spend a later *original* physical coordinate. -/
theorem original_third_living_late_label_budget {ix : Fin 3→Fin 18}
    (E : EarlyThreeLivingDonorRows A b ix) (S : Finset K)
    (seen : ∀ x∈S,∃ i : Fin 18,b i≠0 ∧ nodes A i=x) :
    S.card+(ix 2).val≤21 := by
  classical
  let B := (Finset.univ : Finset (Fin 3)).image (fun q=>nodes A (ix q))
  let U := insert 0 B
  let V := (Finset.Ioi (ix 2)).image (nodes A)
  have read (q : Fin 3) : nodes A (ix q)∈U :=
    Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩))
  have sub : S⊆U∪V := by
    intro x sx
    obtain ⟨i,live,rfl⟩ := seen x sx
    apply Finset.mem_union.mpr
    by_cases later : ix 2 < i
    · exact Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_Ioi.mpr later,rfl⟩)
    · refine Or.inl ?_
      by_cases same : i=ix 2
      · rw [same]
        exact read 2
      · have earlier : i < ix 2 := lt_of_le_of_ne (le_of_not_gt later) same
        rcases E.paidPrefix i earlier live with zero|one|two
        · exact Finset.mem_insert.mpr (Or.inl zero)
        · rw [one]
          exact read 0
        · rw [two]
          exact read 1
  have dB : B.card≤3 := by
    change ((Finset.univ : Finset (Fin 3)).image (fun q=>nodes A (ix q))).card≤3
    exact Finset.card_image_le.trans (by simp)
  have dU : U.card≤B.card+1 := Finset.card_insert_le _ _
  have dV : V.card≤17-(ix 2).val := by
    change ((Finset.Ioi (ix 2)).image (nodes A)).card≤_
    calc
      _≤(Finset.Ioi (ix 2)).card := Finset.card_image_le
      _=17-(ix 2).val := by rw [Fin.card_Ioi]
  have d := (Finset.card_le_card sub).trans (Finset.card_union_le U V)
  have lim := (ix 2).isLt
  omega

theorem original_offunit_signed_score_living_witness {x : K}
    (score : x∈originalOffUnitSignedScores A b) :
    ∃ i : Fin 18,b i≠0 ∧ nodes A i=x := by
  classical
  change x∈(effectiveReflectedScores (reflectedClock A) b).image (fun a=>1-a) at score
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp score
  obtain ⟨_,mass⟩ := mem_effectiveReflectedScores.mp ha
  obtain ⟨i,atA,active⟩ := clockPool_live_witness mass
  refine ⟨i,(mul_ne_zero_iff.mp active).2,?_⟩
  rw [←atA]
  change nodes A i=1-(1-nodes A i)
  rw [sub_sub_cancel]

theorem one_not_original_offunit_signed_scores :
    (1:K)∉originalOffUnitSignedScores A b := by
  classical
  intro score
  change (1:K)∈(effectiveReflectedScores (reflectedClock A) b).image (fun a=>1-a) at score
  obtain ⟨a,ha,one⟩ := Finset.mem_image.mp score
  have z := congrArg (fun x : K=>1-x) one
  rw [sub_sub_cancel,sub_self] at z
  exact (mem_effectiveReflectedScores.mp ha).1 z

variable [CharZero K]

/-- No literal axis is needed for this narrower actual late bound.
At exactly eight internal zeros the third living nonzero label is
in Fin positions 11–15, and the last three outputs are live. -/
theorem actual_entirely_raw_eight_timing_band
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (raw : zeroSpace A 6≤ghostSpace b)
    (eight : ((physicalZeroSites b).erase 0).card=8) :
    ∃ ix : Fin 3→Fin 18,EarlyThreeLivingDonorRows A b ix ∧
      (11:ℕ) ≤ (ix 2).val ∧ (ix 2).val ≤ 15 ∧
      ∀ i : Fin 18,(15:ℕ) ≤ i.val → b i≠0 := by
  obtain ⟨_,ix,E,timing⟩ := actual_entirely_raw_eight_with_third_living_timing strict ho raw
  obtain ⟨earlier,lo⟩ := timing eight
  have enough := actual_original_six_nonunit_signed_score_floor ho
  have cap := original_third_living_late_label_budget E (originalOffUnitSignedScores A b)
    (fun _ h=>original_offunit_signed_score_living_witness h)
  have hi : (ix 2).val≤15 := by omega
  refine ⟨ix,E,lo,hi,?_⟩
  intro i iLate zero
  have pre := earlier i zero
  change i.val < (ix 2).val at pre
  omega

/-- At exactly eight internal raw coordinates, the literal-axis
case has the third living nonzero event in Fin positions 11–14,
and all of the last four original output weights are nonzero.
There is no exclusion of those four possible event positions. -/
theorem actual_minimum_literal_entirely_raw_eight_timing_band
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18} (last : LastActive b t)
    (axis : coordinate (K:=K) t∈treeSpace A 6) (raw : zeroSpace A 6≤ghostSpace b)
    (eight : ((physicalZeroSites b).erase 0).card=8) :
    ∃ ix : Fin 3→Fin 18,EarlyThreeLivingDonorRows A b ix ∧
      (11:ℕ) ≤ (ix 2).val ∧ (ix 2).val ≤ 14 ∧
      ∀ i : Fin 18,(14:ℕ) ≤ i.val → b i≠0 := by
  classical
  obtain ⟨_,ix,E,timing⟩ := actual_entirely_raw_eight_with_third_living_timing strict ho raw
  obtain ⟨rawEarlier,lo⟩ := timing eight
  let U := insert (1:K) (originalOffUnitSignedScores A b)
  have dim : U.card=7 := by
    change (insert (1:K) (originalOffUnitSignedScores A b)).card=7
    rw [Finset.card_insert_of_notMem one_not_original_offunit_signed_scores,
      (actual_minimum_literal_axis_entire_raw_exact_grid strict ho f6 last axis raw).1]
  have covers (x : K) (hx : x∈U) : ∃ i : Fin 18,b i≠0 ∧ nodes A i=x := by
    rcases Finset.mem_insert.mp hx with rfl|score
    · exact ⟨t,last.live,actual_last_active_E6_axis_is_unit strict ho last axis⟩
    · exact original_offunit_signed_score_living_witness score
  have cap := original_third_living_late_label_budget E U covers
  rw [dim] at cap
  have hi : (ix 2).val≤14 := by omega
  refine ⟨ix,E,lo,hi,?_⟩
  intro i iLate zero
  have early := rawEarlier i zero
  change i.val < (ix 2).val at early
  omega

#print axioms original_third_living_late_label_budget
#print axioms actual_entirely_raw_eight_timing_band
#print axioms actual_minimum_literal_entirely_raw_eight_timing_band

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
