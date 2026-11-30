module

public import RKCert.Research.SDIRKSevenQuarticPoleF19
public import RKCert.Research.SDIRKSevenQuarticPoleScalar

@[expose] public section

open RKResearch.Certified.SDIRKSevenQuarticPoleF19
open RKResearch.Certified.SDIRKSevenQuarticPoleScalar

#check quartic_pole_payments
#check reflection_quartic_fourth
#check Reflection.cubic_direction
#check Reflection.quartic_profile
#check Reflection.order_seven
#check Reflection.not_order_eight
#check Arithmetic.cubic_direction
#check Arithmetic.quartic_profile
#check Arithmetic.order_seven
#check Arithmetic.not_order_eight

#print axioms quartic_pole_payments
#print axioms reflection_quartic_fourth
#print axioms Reflection.quartic_profile
#print axioms Reflection.order_seven
#print axioms Reflection.not_order_eight
#print axioms Arithmetic.quartic_profile
#print axioms Arithmetic.order_seven
#print axioms Arithmetic.not_order_eight
