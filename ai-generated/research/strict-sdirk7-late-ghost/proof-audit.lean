module

public import RKCert.Research.SDIRKSevenLateGhostScalar
public import RKCert.Research.SDIRKSevenLateGhostF19

@[expose] public section

open RKResearch.Certified.SDIRKSevenLateGhostScalar
open RKResearch.Certified.SDIRKSevenLateGhostF19

#check two_taps_factor
#check three_taps_gate
#check reflection_ghost_pin
#check affine_helper
#check Reflection.visible_third_cubic
#check Reflection.sixth_ghost_unpaid
#check Arithmetic.suffix_not_reflection
#check Affine.first_active_one

#print axioms two_taps_factor
#print axioms three_taps_gate
#print axioms reflection_ghost_pin
#print axioms affine_helper
#print axioms Reflection.order_seven
#print axioms Reflection.not_order_eight
#print axioms Reflection.sixth_ghost_unpaid
#print axioms Arithmetic.order_seven
#print axioms Arithmetic.not_order_eight
#print axioms Affine.order_seven
#print axioms Affine.not_order_eight
