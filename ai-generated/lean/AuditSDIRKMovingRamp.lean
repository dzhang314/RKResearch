module

import RKCert.ReviewedNative.SDIRKMovingRamp

open RKResearch.Certified.SDIRKReusableCohorts

#check @StageCohort.on_closedPrefix
#check @PlacedCohort.on_prefix_stage
#check @PlacedHistory.append_birth_of_lt
#check @PlacedHistory.append_birth_last
#check @PlacedHistory.append_protected
#check @PlacedHistory.inventory
#check @PlacedHistory.exists_selection
#check @exists_paidMovingState99
#check @MovingState.exists_paidRampSucc
#check @exists_paidMovingRamp
#check @exists_paidMovingState106
#print axioms StageCohort.on_closedPrefix
#print axioms PlacedCohort.on_prefix_stage
#print axioms PlacedHistory.append_birth_of_lt
#print axioms PlacedHistory.append_birth_last
#print axioms PlacedHistory.append_protected
#print axioms PlacedHistory.inventory
#print axioms PlacedHistory.exists_selection
#print axioms exists_paidMovingState99
#print axioms MovingState.exists_paidRampSucc
#print axioms exists_paidMovingRamp
#print axioms exists_paidMovingState106
