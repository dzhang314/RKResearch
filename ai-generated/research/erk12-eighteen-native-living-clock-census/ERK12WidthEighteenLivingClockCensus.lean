module
public import ERK12WidthEighteenSharpRemainingRanks
public import ERK12WidthEighteenSignedLivingFloor
public import ERKNativeGhostRelativeRank

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K]

def physicalLivingSites {s : ℕ} (b : Fin s→K) : Finset (Fin s) := by
  classical
  exact Finset.univ.filter (fun i=>b i≠0)

@[simp] theorem mem_physicalLivingSites {s : ℕ} {b : Fin s→K} {i : Fin s} :
    i∈physicalLivingSites b ↔ b i≠0 := by
  classical
  simp [physicalLivingSites]

theorem physical_zero_live_count {s : ℕ} (b : Fin s→K) :
    (physicalZeroSites b).card+(physicalLivingSites b).card=s := by
  classical
  simpa only [physicalZeroSites,physicalLivingSites,Finset.card_univ,Fintype.card_fin] using
    Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i=>b i=0)

variable [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The signed score test plus the protected unit gives seven original
distinct living clocks. No new tableau, all-positive hypothesis or
distinctness of raw clocks is used. -/
theorem actual_sharp_seven_distinct_living_clocks
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7) :
    7≤((physicalLivingSites b).image (reflectedClock A)).card := by
  classical
  let Y := reflectedClock A
  let S := effectiveReflectedScores Y b
  let C := (physicalLivingSites b).image Y
  have f : 6≤S.card := actual_reflected_signed_scores ho
  have p := actual_sharp_protected_successors_native strict ho f6
  have zero : (0:K)∈C := by
    refine Finset.mem_image.mpr ⟨Fin.last 17,mem_physicalLivingSites.mpr p.lastLive,?_⟩
    change (1:K)-nodes A (Fin.last 17)=0
    rw [p.lastUnit,sub_self]
  have into : insert 0 S⊆C := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|mark
    · exact zero
    · obtain ⟨i,clock,active⟩ := clockPool_live_witness (mem_effectiveReflectedScores.mp mark).2
      exact Finset.mem_image.mpr ⟨i,mem_physicalLivingSites.mpr (mul_ne_zero_iff.mp active).2,clock⟩
  have d := Finset.card_le_card into
  rw [Finset.card_insert_of_notMem (fun zero : (0:K)∈S=>
    (mem_effectiveReflectedScores.mp zero).1 rfl)] at d
  change 7≤C.card
  omega

/-- In the actual sharp residual (necessarily repeated), one more
literal living row is needed than the seven distinct-score lower
bound. Thus there can be at most ten physical zero weights. -/
theorem actual_sharp_at_most_ten_zero_weights
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7) :
    (physicalZeroSites b).card≤10 := by
  classical
  let S := physicalLivingSites b
  let Y := reflectedClock A
  have many : 7≤(S.image Y).card := actual_sharp_seven_distinct_living_clocks strict ho f6
  obtain ⟨_,i,j,ne,bi,bj,eq⟩ := actual_width18_sharp_requires_spill_and_live_peers strict ho f6
  have more : (S.image Y).card<S.card := lt_of_le_of_ne Finset.card_image_le (fun same=>by
    apply ne
    exact (Finset.card_image_iff.mp same) (mem_physicalLivingSites.mpr bi)
      (mem_physicalLivingSites.mpr bj) eq)
  have total := physical_zero_live_count b
  change (physicalZeroSites b).card+S.card=18 at total
  omega

#print axioms actual_sharp_seven_distinct_living_clocks
#print axioms actual_sharp_at_most_ten_zero_weights

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
