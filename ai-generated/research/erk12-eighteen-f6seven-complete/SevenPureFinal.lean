module

public import Init

@[expose] public section

namespace RKResearch.ERK12SevenPureFinal

theorem twoDistinctEarly (alive goneSuffix early : Nat)
    (ha : alive = 8) (hs : goneSuffix ≤ 6) (hc : alive = early+goneSuffix) :
    2 ≤ early := by omega

theorem lateReimbursement (r core early deleted : Nat)
    (hc : core+r+deleted ≤ 5) (he : early+deleted = 12) :
    6+r ≤ early-core-1 := by omega

theorem rawForeignMarks (raw models nonzeroForeign zeroMark : Nat)
    (hr : raw = 10) (hm : 5 ≤ models)
    (hf : models+2*nonzeroForeign ≤ raw) (hz : zeroMark ≤ 1) :
    nonzeroForeign ≤ 2 ∧ nonzeroForeign+zeroMark ≤ 3 := by omega

theorem biggerLengthCompletion (r n opens marks : Nat)
    (hr : 4 ≤ r) (hn : 6+r ≤ n)
    (ho : opens = 5) (hm : marks ≤ 3) :
    2 ≤ n-opens-marks := by omega

theorem zeroHeadException (r marks s : Nat)
    (hr : 4 ≤ r) (hm : marks ≤ 3) (hs : s+marks+1 = r)
    (hzero : s = 0) : r = 4 ∧ marks = 3 := by omega

#print axioms twoDistinctEarly
#print axioms lateReimbursement
#print axioms rawForeignMarks
#print axioms biggerLengthCompletion
#print axioms zeroHeadException

end RKResearch.ERK12SevenPureFinal
