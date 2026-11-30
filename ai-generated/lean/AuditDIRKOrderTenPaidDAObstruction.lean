module

public import RKCert.ReviewedNative.DIRKOrderTenPaidDAObstructionScalar
public import RKCert.ReviewedNative.DIRKOrderTenPaidDAField

@[expose] public section

open RKResearch.Certified.Graded.PaidDAObstructionScalar
open RKResearch.Certified.Graded.PaidDAField

#check all_fixed_da_defects
#check shift_cancel
#check weightedShift
#check tapOne
#check tapTwo
#check tapThree
#check affineDefect_addShift
#check affineDefect_of_affine
#check not_affine_compensated

#print axioms all_fixed_da_defects
#print axioms shift_cancel
#print axioms tapTwo
#print axioms tapThree
#print axioms affineDefect_of_affine
#print axioms weightedShift
#print axioms not_affine_compensated
