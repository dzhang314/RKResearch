module

public import RKCert.Research.SDIRKSevenTwoGhostScalar
public import RKCert.Research.SDIRKSevenTwoGhostF19

@[expose] public section

open RKResearch.Certified.SDIRKSevenTwoGhostScalar
open RKResearch.Certified.SDIRKSevenTwoGhostF19

#check seven_active_rank
#check gram_kernel
#check centered_radius_pivot
#check parity_det
#check crt_gram_det
#check Centered.order_seven
#check Centered.bad_value
#check Centered.not_order_eight
#check Affine.order_seven
#check Affine.not_order_eight

#print axioms seven_active_rank
#print axioms gram_kernel
#print axioms centered_radius_pivot
#print axioms parity_det
#print axioms crt_gram_det
#print axioms Centered.order_seven
#print axioms Centered.not_order_eight
#print axioms Affine.order_seven
#print axioms Affine.not_order_eight
