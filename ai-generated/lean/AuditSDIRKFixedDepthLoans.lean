module

public import RKCert.ReviewedNative.SDIRKFixedDepthLoans

public section

open RKResearch.Certified.SDIRKReusableCohorts

#check @fixedDepthCopyMarks_entry
#check @fixedDepthCopyDemand_add_marks_le
#check @fixedDepthFresh_eq_of_steady
#check @fixedDepthLoan_capacity
#check @fixedDepthLoan_before_of_later
#check @FixedDepthEntry.copyHistory
#check @PlacedHistory.exists_fixedDepth_loans
#print axioms fixedDepthCopyMarks_entry
#print axioms fixedDepthCopyDemand_add_marks_le
#print axioms fixedDepthFresh_eq_of_steady
#print axioms fixedDepthLoan_capacity
#print axioms fixedDepthLoan_before_of_later
#print axioms FixedDepthEntry.copyHistory
#print axioms PlacedHistory.exists_fixedDepth_loans

/-- The real entry copy history retains the left-role clock and row
of each marked index, not the disjoint right-role sample banks. -/
example {K : Type*} [Field K] {p L extra : ℕ} (E : FixedDepthEntry K p L extra)
    (big : 10≤L) (i : Fin (fixedDepthCopyMarks L (fixedDepthIndex L))) :
    let C := (E.copyHistory big).birth (fixedDepthIndex L) le_rfl (Nat.lt_succ_self _)
    let j := Sum.inl (i.cast (fixedDepthCopyMarks_entry big))
    C.clock i = E.cohort.clock j ∧ C.rows.stage i = E.cohort.rows.stage j :=
  ⟨rfl,rfl⟩
