module

import RKCert.ReviewedNative.SDIRKProtectedCopyLift

open RKResearch.Certified.SDIRKReusableCohorts

#check @protectedCopyQuotient
#check @protectedCopyKeep
#check @StageCohort.exists_paidReflectedCopyLift
#print axioms StageCohort.exists_paidReflectedCopyLift

#check @protectedChronologicalEquiv
#check @protectedFolded_chronological
#print axioms protectedFolded_chronological
