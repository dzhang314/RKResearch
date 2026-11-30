module
public import ERK12WidthEighteenAllRawCensus

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The real-first all-raw census sharpens to an exact signed
aggregate census. Every nonunit living numerical label is in
the paid nonzero reflected-score support. It cannot be an
opposing-mass invisible pair. -/
theorem actual_all_raw_signed_reflected_scores_exact
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b) :
    (physicalLivingSites b).image (reflectedClock A)=
      insert (0:K) (effectiveReflectedScores (reflectedClock A) b) := by
  let Y := reflectedClock A
  let C := (physicalLivingSites b).image Y
  let S := effectiveReflectedScores Y b
  have ex := (actual_sharp_all_raw_census strict ho f6 allRaw).2.2.1
  have card : C.card=7 := ex
  have bound : 6≤S.card := actual_reflected_signed_scores ho
  have prot := actual_sharp_protected_successors_native strict ho f6
  have origin : (0:K)∈C := by
    refine Finset.mem_image.mpr ⟨Fin.last 17,mem_physicalLivingSites.mpr prot.lastLive,?_⟩
    change (1:K)-nodes A (Fin.last 17)=0
    rw [prot.lastUnit,sub_self]
  have sub : insert (0:K) S⊆C := by
    intro a ma
    rcases Finset.mem_insert.mp ma with equal|seen
    · subst a; exact origin
    · obtain ⟨i,clock,nonzero⟩ := clockPool_live_witness (mem_effectiveReflectedScores.mp seen).2
      exact Finset.mem_image.mpr
        ⟨i,mem_physicalLivingSites.mpr ((mul_ne_zero_iff.mp nonzero).2),clock⟩
  have off : (0:K)∉S := fun zero=>(mem_effectiveReflectedScores.mp zero).1 rfl
  have enough : C.card≤(insert (0:K) S).card := by
    rw [card,Finset.card_insert_of_notMem off]
    omega
  exact (Finset.eq_of_subset_of_card_le sub enough).symm

theorem actual_all_raw_nonunit_living_clock_mass_nonzero
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    {i : Fin 18} (live : b i≠0) (nonunit : nodes A i≠1) :
    clockCharge 1 (reflectedClock A) b (reflectedClock A i)≠0 := by
  have idx := Finset.mem_image_of_mem (reflectedClock A) (mem_physicalLivingSites.mpr live)
  rw [actual_all_raw_signed_reflected_scores_exact strict ho f6 allRaw] at idx
  rcases Finset.mem_insert.mp idx with wrong|seen
  · change (1:K)-nodes A i=0 at wrong
    exact (nonunit (sub_eq_zero.mp wrong).symm).elim
  · exact (mem_effectiveReflectedScores.mp seen).2

#print axioms actual_all_raw_signed_reflected_scores_exact
#print axioms actual_all_raw_nonunit_living_clock_mass_nonzero

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
