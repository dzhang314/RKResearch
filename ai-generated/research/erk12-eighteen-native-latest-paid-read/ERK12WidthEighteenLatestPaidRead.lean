module

public import ERKFiniteTreeRankCompressionNext
public import RKCert.ReviewedNative.ERKOrderTwelveEndpoint

@[expose] public section

/-! # A true late relation cannot have an unpaid latest physical coordinate -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse FiniteRootedTree
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The chronologically latest nonzero coefficient of any true
grade-ten annihilator is at an original nonzero b entry. A raw pivot
would allow a strict seventeen-stage ordinary order-twelve tableau. -/
theorem actual_width_eighteen_latest_grade_ten_read_live
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 12 A b)
    {r : Fin 18 → K} (paid : r ∈ annih (treeSpace A 10)) {i : Fin 18}
    (active : r i ≠ 0) (latest : ∀ j, i < j → r j = 0) :
    b i ≠ 0 := by
  intro raw
  have rel (t : FiniteRootedTree) (ht : (t.order : ℕ) ≤ 11) :
      (∑ j, r j * Φ t A j) = 0 := by
    simpa only [row_apply,dotProduct] using
      (mem_annih.mp paid) _ (Φ_mem_treeSpace A t (by omega))
  obtain ⟨strong,newOrder⟩ :=
    finite_tree_relation_raw_next_order (n:=17) (p:=11) strict ho r i active latest raw rel
  exact (by decide : ¬ 18 ≤ 17) (newOrder.erk_order_twelve_stages_field strong)

/-- This is about original b, not pooled weights or chronological
reordering by the numerical clock. No pure-rank premise is needed. -/
theorem actual_width_eighteen_latest_first_seed_live
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 12 A b)
    (nonaligned : firstSeed A b ≠ 0) :
    ∃ i : Fin 18, firstSeed A b i ≠ 0 ∧ b i ≠ 0 ∧
      ∀ j, i < j → firstSeed A b j = 0 := by
  classical
  let r := firstSeed A b
  let S := (Finset.univ : Finset (Fin 18)).filter fun i => r i ≠ 0
  have nonempty : S.Nonempty := by
    by_contra none
    apply nonaligned
    funext i
    change r i = 0
    by_contra active
    exact none ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,active⟩⟩
  let i := S.max' nonempty
  have active : r i ≠ 0 := (Finset.mem_filter.mp (S.max'_mem nonempty)).2
  have latest : ∀ j, i < j → r j = 0 := by
    intro j ji
    by_contra activeJ
    exact (not_le_of_gt ji)
      (S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,activeJ⟩))
  have paid : r ∈ annih (treeSpace A 10) :=
    reflectedStageRow_annih ho 10 0 (by decide)
  exact ⟨i,active,actual_width_eighteen_latest_grade_ten_read_live strict ho paid active latest,
    latest⟩

#print axioms actual_width_eighteen_latest_grade_ten_read_live
#print axioms actual_width_eighteen_latest_first_seed_live

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
