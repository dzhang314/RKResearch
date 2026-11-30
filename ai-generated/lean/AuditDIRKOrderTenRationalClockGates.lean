module

public import RKCert.ReviewedNative.DIRKOrderTenRationalPoleScalars

@[expose] public section

open RKResearch.Certified.DIRKTenRationalPoles

#check coefficient_system
#check paired_rational_guards
#check no_rat_root_of_prime
#check no_rat_root_jacobi
#check no_prescribed_pole
#check fixed_front_two_fifths_no_rat
#check fixed_front_two_thirds_degenerate

#print axioms coefficient_system
#print axioms paired_rational_guards
#print axioms no_rat_root_of_prime
#print axioms no_rat_root_jacobi
#print axioms no_prescribed_pole
#print axioms fixed_front_two_fifths_no_rat
#print axioms fixed_front_two_thirds_degenerate
