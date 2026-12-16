module

public import RKCert.ReviewedNative.SDIRKFixedDepthSteadyAppend

public section

open RKResearch.Certified.SDIRKReusableCohorts

#check @fixedDepthExtra
#check @FixedDepthSteadyAppend.copyPosition
#check @FixedDepthSteadyAppend.noncopyPosition
#check @FixedDepthSteadyAppend.copyHistory
#check @PlacedHistory.exists_paid_fixedDepthSteadyAppend
#check @FixedDepthEntry.exists_paidFirstWarmupAppend
#print axioms fixedDepthExtra
#print axioms FixedDepthSteadyAppend.copyPosition
#print axioms FixedDepthSteadyAppend.noncopyPosition
#print axioms FixedDepthSteadyAppend.copyHistory
#print axioms PlacedHistory.exists_paid_fixedDepthSteadyAppend
#print axioms FixedDepthEntry.exists_paidFirstWarmupAppend

/-- The completed steady append does not choose new clock values for
the actual marks of any already placed birth. -/
example {K : Type*} [Field K] {old L n m : ℕ} {A : Matrix (Fin old) (Fin old) K}
    {H : PlacedHistory A (fixedDepthIndex L) n (fixedDepthCopyMarks L) (fun j => j+L+2)}
    {c : Fin (fixedDepthCopyMarks L n) → K} {x : Fin (fixedDepthNoncopySlots L n) → K}
    (T : FixedDepthSteadyAppend H c x)
    (first : fixedDepthIndex L≤m) (before : m<n) (i : Fin (fixedDepthCopyMarks L m)) :
    let C := T.copyHistory.birth m first (before.trans (Nat.lt_succ_self n))
    let B := H.birth m first before
    C.clock i=B.clock i ∧ C.rows.stage i=(B.rows.stage i).castAdd (fixedDepthExtra L n) := by
  dsimp [FixedDepthSteadyAppend.copyHistory]
  rw [PlacedHistory.append_birth_of_lt _ _ _ _ first before]
  exact ⟨rfl,rfl⟩
