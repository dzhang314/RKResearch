module

public import RKCert.ReviewedNative.SDIRK8ShiftedScalarDefs

@[expose] public section

namespace RKResearch.Certified.Graded.ShiftedWords
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 2000000 in
theorem mod_single0 (g z : K) :
    241920*model (oneProg g 0 z) 1=8*(asix g 0-6*z)*M g+(6-2*(0:K))*L g := by
  norm_num [oneProg,List.replicate_succ,model,asix,M,L]
  ring

set_option maxHeartbeats 2000000 in
theorem mod_single1 (g z : K) :
    241920*model (oneProg g 1 z) 1=8*(asix g 1-6*z)*M g+(6-2*(1:K))*L g := by
  norm_num [oneProg,List.replicate_succ,model,asix,M,L]
  ring

set_option maxHeartbeats 2000000 in
theorem mod_single2 (g z : K) :
    241920*model (oneProg g 2 z) 1=8*(asix g 2-6*z)*M g+(6-2*(2:K))*L g := by
  norm_num [oneProg,List.replicate_succ,model,asix,M,L]
  ring

set_option maxHeartbeats 2000000 in
theorem mod_single3 (g z : K) :
    241920*model (oneProg g 3 z) 1=8*(asix g 3-6*z)*M g+(6-2*(3:K))*L g := by
  norm_num [oneProg,List.replicate_succ,model,asix,M,L]
  ring

end RKResearch.Certified.Graded.ShiftedWords
