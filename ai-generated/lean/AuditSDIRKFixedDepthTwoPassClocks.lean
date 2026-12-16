module

public import RKCert.ReviewedNative.SDIRKFixedDepthTwoPassClocks

public section

open RKResearch.Certified.SDIRKReusableCohorts

#check @fixedDepthFresh_partition
#check @FixedDepthEntry.exists_noncopyClocks_on_box
#check @FixedDepthNoncopyClocks.offEntry
#check @FixedDepthNoncopyClocks.banksDisjoint
#check @FixedDepthNoncopyClocks.banks
#check @fixedDepthEarlierCopy_mem_of_later
#check @fixedDepthFutureVisits_mem_of_owner
#check @exists_fixedDepthCopyClocks_on_box
#print axioms fixedDepthFresh_partition
#print axioms FixedDepthEntry.exists_noncopyClocks_on_box
#print axioms FixedDepthNoncopyClocks.offEntry
#print axioms FixedDepthNoncopyClocks.banksDisjoint
#print axioms FixedDepthNoncopyClocks.banks
#print axioms fixedDepthEarlierCopy_mem_of_later
#print axioms fixedDepthFutureVisits_mem_of_owner
#print axioms exists_fixedDepthCopyClocks_on_box

/-- The noncopy box forbids the literal copy history present at entry,
not a newly rechosen clock assignment carrying the same label. -/
example {K : Type*} [Field K] {P L extra N n : ℕ} (E : FixedDepthEntry K P L extra)
    (big : 10≤L) {box : Finset K} (B : FixedDepthNoncopyClocks E N n box)
    (i : Fin (fixedDepthNoncopySlots L n)) (j : Fin (fixedDepthCopyMarks L (fixedDepthIndex L))) :
    let entry := (E.copyHistory big).birth (fixedDepthIndex L) le_rfl (Nat.lt_succ_self _)
    B.clock i≠entry.clock j :=
  B.offEntry i (j.cast (fixedDepthCopyMarks_entry big))

/-- A later actual loan owner certifies that the corresponding future
noncopy clocks were included in the earlier copy's avoid set. -/
example {K : Type*} [Field K] {L n m N oldWidth : ℕ}
    {A : Matrix (Fin oldWidth) (Fin oldWidth) K}
    (H : PlacedHistory A (fixedDepthIndex L) m (fixedDepthCopyMarks L) (fun k => k+L+2))
    {cutStart : fixedDepthIndex L≤fixedDepthLoanCut L m}
    (loan : H.YoungestLoans (fixedDepthLoanCut L m) (fixedDepthCopyDemand L m) (m+2) cutStart)
    (k : Fin (fixedDepthCopyDemand L m)) (owner : (loan.pick k).1.val=n) (bound : m≤N)
    {box : Finset K} {old : Fin (fixedDepthCopyTotal L n) → K}
    {noncopy : ∀ t, Fin (fixedDepthNoncopySlots L t) → K}
    (C : FixedDepthCopyClocks L n N box old noncopy)
    (i : Fin (fixedDepthCopyMarks L n)) (j : Fin (fixedDepthNoncopySlots L m)) :
    C.clock i≠noncopy m j :=
  C.offFuture i m (fixedDepthFutureVisits_mem_of_owner (owner ▸ (loan.pick k).1.property) bound) j
