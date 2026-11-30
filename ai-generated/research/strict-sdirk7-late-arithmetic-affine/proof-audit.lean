module

public import RKCert.Research.SDIRKSevenLateArithmeticAffine
public import RKCert.Research.SDIRKSevenLateArithmeticAffineF19

@[expose] public section

open RKResearch.Certified.SDIRKSevenLateArithmeticAffine
open RKResearch.Certified.SDIRKSevenLateArithmeticAffineF19

#check pin_den_ne
#check arithmetic_ghost_pin
#check terminal_identity
#check singular_hull_compatibility
#check affine_den_ne
#check order_seven
#check not_order_eight
#check first_active_one
#check visible_opening

#print axioms pin_den_ne
#print axioms arithmetic_ghost_pin
#print axioms terminal_identity
#print axioms singular_hull_compatibility
#print axioms affine_den_ne
#print axioms order_seven
#print axioms not_order_eight
#print axioms visible_opening
