module

public import RKCert.Research.SDIRKSevenFourZerosScalar
public import RKCert.Research.SDIRKSevenOpenerQuartic

@[expose] public section

open RKResearch.Certified.SDIRKSevenFourZerosScalar
open RKResearch.Certified.SDIRKSevenOpenerQuartic

#check head_cases
#check head_den_ne
#check ap_interpolation
#check double_opening
#check zero_clock_three_prior
#check second_active_impossible
#check no_polar_center

#print axioms head_cases
#print axioms head_den_ne
#print axioms ap_interpolation
#print axioms double_opening
#print axioms zero_clock_three_prior
#print axioms second_active_impossible
#print axioms invariant_mass_zero
#print axioms no_polar_center
