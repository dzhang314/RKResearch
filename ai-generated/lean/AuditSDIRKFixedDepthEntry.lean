module

import RKCert.ReviewedNative.SDIRKFixedDepthEntry

open RKResearch.Certified.SDIRKReusableCohorts

#check @movingDepth_before_fixedDepth
#check @exists_paidFixedDepthPrecursor
#check @FixedDepthEntry.position
#check @FixedDepthEntry.base
#check @FixedDepthEntry.deep
#check @exists_paidFixedDepthEntry
#print axioms movingDepth_before_fixedDepth
#print axioms exists_paidFixedDepthPrecursor
#print axioms exists_paidFixedDepthEntry
