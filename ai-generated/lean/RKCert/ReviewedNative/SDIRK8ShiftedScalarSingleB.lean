module

public import RKCert.ReviewedNative.SDIRK8ShiftedScalarDefs

@[expose] public section

namespace RKResearch.Certified.Graded.ShiftedWords
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 2000000 in
theorem mod_single4 (g z : K) :
    241920*model (oneProg g 4 z) 1=8*(asix g 4-6*z)*M g+(6-2*(4:K))*L g := by
  norm_num [oneProg,List.replicate_succ,model,asix,M,L]
  ring

set_option maxHeartbeats 2000000 in
theorem mod_single5 (g z : K) :
    241920*model (oneProg g 5 z) 1=8*(asix g 5-6*z)*M g+(6-2*(5:K))*L g := by
  norm_num [oneProg,List.replicate_succ,model,asix,M,L]
  ring

set_option maxHeartbeats 2000000 in
theorem mod_single6 (g z : K) :
    241920*model (oneProg g 6 z) 1=8*(asix g 6-6*z)*M g+(6-2*(6:K))*L g := by
  norm_num [oneProg,List.replicate_succ,model,asix,M,L]
  ring

end RKResearch.Certified.Graded.ShiftedWords
