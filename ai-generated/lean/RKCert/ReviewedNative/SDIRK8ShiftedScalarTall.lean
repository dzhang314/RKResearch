module

public import RKCert.ReviewedNative.SDIRK8ShiftedScalarDefs

@[expose] public section

namespace RKResearch.Certified.Graded.ShiftedWords
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 2000000 in
theorem mod_tall6 (g : K) :
    5040*model (List.replicate 6 (.hop g)) 1=M g := by
  norm_num [List.replicate_succ,model,M]
  ring

set_option maxHeartbeats 2000000 in
theorem mod_tall7 (g : K) :
    40320*model (List.replicate 7 (.hop g)) 1=L g := by
  norm_num [List.replicate_succ,model,L]
  ring

end RKResearch.Certified.Graded.ShiftedWords
