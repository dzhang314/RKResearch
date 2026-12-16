module

public import RKCert.ReviewedNative.SDIRKFixedDepthOwnerReceipts

public section

open RKResearch.Certified.SDIRKReusableCohorts

#check @fixedDepthCopyTotal_le
#check @fixedDepthCopyOrdinal
#check @FixedDepthCopyClockAudit.loanReceipts
#check @FixedDepthEntry.exists_noncopyBook
#check @FixedDepthEntry.copyClockAudit
#check @FixedDepthCopyClockAudit.onAppend
#check @FixedDepthCopyClockAudit.exists_paidSucc
#print axioms fixedDepthCopyTotal_le
#print axioms fixedDepthCopyOrdinal
#print axioms FixedDepthCopyClockAudit.loanReceipts
#print axioms FixedDepthEntry.exists_noncopyBook
#print axioms FixedDepthEntry.copyClockAudit
#print axioms FixedDepthCopyClockAudit.onAppend
#print axioms FixedDepthCopyClockAudit.exists_paidSucc

/-- The receipt identifies the actual birth-local clock at its
immutable global ordinal, including through previous closed appends. -/
example {K : Type*} [Field K] {old L n m N : ℕ} {A : Matrix (Fin old) (Fin old) K}
    {H : PlacedHistory A (fixedDepthIndex L) n (fixedDepthCopyMarks L) (fun t => t+L+2)}
    {noncopy : ∀ t, Fin (fixedDepthNoncopySlots L t) → K}
    (T : FixedDepthCopyClockAudit H N noncopy) (first : fixedDepthIndex L≤m) (before : m<n)
    (i : Fin (fixedDepthCopyMarks L m)) :
    let j := fixedDepthCopyOrdinal first before i
    j.val = fixedDepthCopyTotal L m+i.val ∧
      (H.birth m first before).clock i = T.clockMap j :=
  ⟨rfl,T.clockAt m first before i⟩
