module

import RKCert.ReviewedNative.SDIRKCopiedCohorts

open RKResearch.Certified.SDIRKReusableCohorts

#check @copiedStrictFeed
#check @StageCohort.copiedStrictFeed_hits_column
#check @StageCohort.foldRetained
#check @StageCohort.copiedHead_preserves

#print axioms copiedStrictFeed
#print axioms StageCohort.copiedStrictFeed_hits_column
#print axioms StageCohort.foldRetained
#print axioms StageCohort.copiedHead_preserves
