module

public import RKCert.ReviewedNative.DIRKOrderTwelveFifteenLegendre

@[expose] public section

open RKResearch.Certified.Graded.OrderTwelveFifteen

#check equality_frame
#check EqualityFrame.lastInSix
#check EqualityFrame.lastOutFive
#check EqualityFrame.lastClean
#check EqualityFrame.quadraticInvisible
#check EqualityFrame.nonC2_ranks
#check legendre_in_six
#check nonC2_clock_zero_row_reads_something

#print axioms equality_frame
#print axioms legendre_in_six
#print axioms grade_six_defect_zero_at_readless_row
#print axioms nonC2_clock_zero_row_reads_something
