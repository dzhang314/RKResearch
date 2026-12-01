module
public import ERKNativeLiteralClockBudget

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12

open scoped Classical
noncomputable section

variable {ι K : Type*} [LinearOrder ι] [DecidableEq K]

/-- A special label spends one opening event on its first physical
row. Ordinary labels spend no opening event. -/
def literalOpeningLabels (R : Finset ι) (c : ι→K) (J : Finset K) : Finset K :=
  (R.image c) ∩ J

/-- An ordinary label spends one residual event at its first row;
a special label spends a residual event only at a completion. -/
def literalResidualLabels (R : Finset ι) (c : ι→K) (J : Finset K) : Finset K :=
  ((R.image c) \ J) ∪ (completionRows R c).image c

/-- The two event clocks charge each original physical row exactly
once, as long as only special labels repeat and there are no triples.
This is an abstract row-set identity, not an order condition. -/
theorem literal_split_event_count (R : Finset ι) (c : ι→K) (J : Finset K)
    (special : ∀ i∈R,∀ j∈R,i < j → c i=c j → c j∈J)
    (noThree : ∀ i∈R,∀ j∈R,∀ k∈R,i < j → j < k → c i=c j → c j=c k → False) :
    (literalOpeningLabels R c J).card+(literalResidualLabels R c J).card=R.card := by
  have completed : (completionRows R c).image c ⊆ J := by
    intro a h
    obtain ⟨j,jC,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨jR,i,iR,ij,eq⟩ := mem_completion_rows.mp jC
    exact special i iR j jR ij eq
  have disjoint : Disjoint ((R.image c) \ J) ((completionRows R c).image c) :=
    Finset.disjoint_left.mpr (fun _ ha hc=>(Finset.mem_sdiff.mp ha).2 (completed hc))
  rw [literalOpeningLabels,literalResidualLabels,Finset.card_union_of_disjoint disjoint,
    ←Nat.add_assoc,Finset.card_inter_add_card_sdiff,
    Finset.card_image_of_injOn (completion_clock_inj_of_no_three R c noThree)]
  exact literal_distinct_plus_completions_eq_rows R c

#print axioms literal_split_event_count

end
end RKResearch.Certified.Graded.ERK12
end
