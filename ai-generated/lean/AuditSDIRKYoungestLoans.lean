module

public import RKCert.ReviewedNative.SDIRKYoungestLoans

public section

namespace RKResearch.Certified.SDIRKReusableCohorts.PlacedHistory

#check loanOffset
#check restrict_marks
#check YoungestLoans.ordinal
#check YoungestLoans.owned
#check exists_youngest_loans
#print axioms loanOffset
#print axioms restrict_marks
#print axioms YoungestLoans.ordinal
#print axioms YoungestLoans.owned
#print axioms exists_youngest_loans

/-- Exercise role restriction against actual original birth coordinates,
allowing height and count both to vary by birth. -/
example {K : Type*} [Field K] {width first next cut demand d : ℕ}
    {A : Matrix (Fin width) (Fin width) K} {marks count height : ℕ → ℕ}
    (H : PlacedHistory A first next marks height) (slot : ∀ m, Fin (count m) ↪ Fin (marks m))
    (left : first ≤ cut) (right : cut ≤ next)
    (covered : ∀ m ∈ Finset.Ico cut next, d ≤ height m)
    (capacity : demand ≤ loanOffset count cut next) :
    ∃ (P : YoungestLoans (H.restrict_marks count slot) cut demand d left), ∀ i,
      let m := (P.pick i).1
      let j := slot m.val (P.pick i).2
      let C := H.birth m.val (left.trans (Finset.mem_Ico.mp m.property).1)
            (Finset.mem_Ico.mp m.property).2
      P.actual.clock i = C.clock j ∧ P.actual.rows.stage i = C.rows.stage j := by
  rcases exists_youngest_loans (H.restrict_marks count slot) left right covered capacity with ⟨P⟩
  exact ⟨P, P.owned⟩

end RKResearch.Certified.SDIRKReusableCohorts.PlacedHistory
