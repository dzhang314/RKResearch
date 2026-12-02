module

public import RKCert.ReviewedNative.SDIRK8ShiftedScalarDefs

@[expose] public section

namespace RKResearch.Certified.Graded.ShiftedWords
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 2000000 in
theorem mod_pair34 (g : K) :
    (40320*36)*model (twoProg g 3 4 (alpha g 3) (alpha g 4)) 1=6*P g+(0:K)*L g := by
  norm_num [twoProg,List.replicate_succ,model,alpha,asix,P,L]
  ring

set_option maxHeartbeats 2000000 in
theorem mod_pair35 (g : K) :
    (40320*36)*model (twoProg g 3 5 (alpha g 3) (alpha g 5)) 1=3*P g+(0:K)*L g := by
  norm_num [twoProg,List.replicate_succ,model,alpha,asix,P,L]
  ring

set_option maxHeartbeats 2000000 in
theorem mod_pair45 (g : K) :
    (40320*36)*model (twoProg g 4 5 (alpha g 4) (alpha g 5)) 1=4*P g+(8:K)*L g := by
  norm_num [twoProg,List.replicate_succ,model,alpha,asix,P,L]
  ring

end RKResearch.Certified.Graded.ShiftedWords
