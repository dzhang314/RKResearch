module

public import RKCert.ReviewedNative.DIRKOrderTenRationalLocalResidues

@[expose] public section

open RKResearch.Certified.DIRKTenRationalLocalResidues

#check neg_case_ledger
#check mod11_origin_two_cut
#check mod29_double_root_reduction
#check mod29_remaining_suffixes

#print axioms neg_case_ledger
#print axioms mod11_origin_two_cut
#print axioms mod29_double_root_reduction
#print axioms mod29_remaining_suffixes
