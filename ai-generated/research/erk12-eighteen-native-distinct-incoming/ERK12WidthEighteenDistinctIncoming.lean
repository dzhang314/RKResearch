module
public import ERK12WidthEighteenPhysicalLastActive
public import RKCert.ReviewedNative.MergeEqualRows

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse
open scoped Matrix

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- A literal duplicate incoming row could be merged into its
earlier twin with all original elementary weights preserved.
The checked ordinary floor rules this out at width eighteen. -/
theorem actual_width_eighteen_distinct_incoming_rows
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) :
    Function.Injective (fun i : Fin 18=>A i) := by
  have impossible {a z : Fin 18} (earlier : a<z) (equal : A a=A z) : False := by
    obtain ⟨B,w,strictB,orderB⟩ := exists_merge_equal_rows (n:=17) strict ho
      earlier (congrFun equal)
    exact (by decide : ¬(18≤17)) (orderB.erk_order_twelve_stages_field strictB)
  intro i j equal
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (impossible lt equal).elim
  · exact eq
  · exact (impossible gt equal.symm).elim

/-- The actual second physical clock is nonzero: if it were zero,
strict chronology would make its row the same as the first. -/
theorem actual_width_eighteen_second_clock_ne_zero
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) :
    nodes A (1:Fin 18)≠0 := by
  intro z
  have lower (j : Fin 18) (hj : j≠0) : (1:Fin 18)≤j := by
    by_contra! lt
    exact hj ((Fin.lt_one_iff j).mp lt)
  have row0 (j : Fin 18) : A 0 j=0 := strict _ _ (Fin.zero_le j)
  have row1 (j : Fin 18) : A 1 j=0 := by
    by_cases origin : j=0
    · subst j
      simpa only [nodes,Matrix.mulVec,dotProduct,Pi.one_apply,mul_one,
        Fin.sum_univ_succ,strict _ _ (lower _ (Fin.succ_ne_zero _)),
        Finset.sum_const_zero,add_zero] using z
    · exact strict _ _ (lower _ origin)
  have eq : A (0:Fin 18)=A (1:Fin 18) := funext (fun j=>(row0 j).trans (row1 j).symm)
  exact (by decide : (0:Fin 18)≠1) (actual_width_eighteen_distinct_incoming_rows strict ho eq)

#print axioms actual_width_eighteen_distinct_incoming_rows
#print axioms actual_width_eighteen_second_clock_ne_zero

end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
