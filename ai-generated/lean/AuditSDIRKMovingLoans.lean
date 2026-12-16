module

import RKCert.ReviewedNative.SDIRKMovingLoanLift

open RKResearch.Certified.SDIRKReusableCohorts

#check movingDepth_succ_le
#check @movingDepth_eq_sqrt
#check @moving_live_mark_budget
#check @moving_recent_copy_capacity
#check @MovingState.liveCohort_injective
#check @MovingState.exists_copy_selection
#check @MovingAppend.retained
#check @MovingState.protectedAppend
#check @movingIncrement_early
#check @MovingState.exists_paidMovingSucc
#check @exists_paidMovingState
#print axioms movingDepth_succ_le
#print axioms movingDepth_eq_sqrt
#print axioms moving_live_mark_budget
#print axioms moving_recent_copy_capacity
#print axioms MovingState.liveCohort_injective
#print axioms MovingState.exists_copy_selection
#print axioms MovingAppend.retained
#print axioms MovingState.protectedAppend
#print axioms movingIncrement_early
#print axioms MovingState.exists_paidMovingSucc
#print axioms exists_paidMovingState
