module

public import RKCert.ERKOrderNineFiveRankNine
public import RKCert.ERKOrderNineFixedRadauCharZero
public import RKCert.ERKLowAdjoint

@[expose] public section

#print axioms RKCert.Paired.order9_nodal_radau
#print axioms RKCert.Paired.radau_ratio_three_fourths
#print axioms RKCert.Paired.radau_ratio_half
#print axioms RKCert.Paired.gradeFive_nine_state_directions
#print axioms RKCert.Paired.order9_five_on_weights_nonzero
#print axioms RKCert.Paired.state_defect_five_zero_on
#print axioms RKCert.Paired.on_pair_ratio_of_primitive_tests
#print axioms RKCert.Paired.order9_five_off_five_on_rank_nine_impossible
#print axioms RKCert.Paired.order9_five_on_off_rank_ten
#print axioms RKCert.Paired.order9_five_on_off_stage_five_split
#print axioms RKCert.Paired.fixedRadauCompatInt_mod353
#print axioms RKCert.Paired.fixedRadauCompat_nonzero
#print axioms RKCert.Paired.fixedRadau_late_scalar_gate
#print axioms RKCert.Paired.orderAdjoint_annih
#print axioms RKCert.Paired.orderAdjoint_of_D1
#check RKCert.Paired.order9_five_on_off_stage_five_split
#check RKCert.Paired.fixedRadau_late_scalar_gate
