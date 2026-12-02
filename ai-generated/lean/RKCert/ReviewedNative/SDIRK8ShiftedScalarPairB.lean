module

public import RKCert.ReviewedNative.SDIRK8ShiftedScalarDefs

@[expose] public section

namespace RKResearch.Certified.Graded.ShiftedWords
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 2000000 in
theorem mod_pair15 (g : K) :
    (40320*36)*model (twoProg g 1 5 (alpha g 1) (alpha g 5)) 1=1*P g+(-16:K)*L g := by
  norm_num [twoProg,List.replicate_succ,model,alpha,asix,P,L]
  ring

set_option maxHeartbeats 2000000 in
theorem mod_pair23 (g : K) :
    (40320*36)*model (twoProg g 2 3 (alpha g 2) (alpha g 3)) 1=6*P g+(0:K)*L g := by
  norm_num [twoProg,List.replicate_succ,model,alpha,asix,P,L]
  ring

set_option maxHeartbeats 2000000 in
theorem mod_pair24 (g : K) :
    (40320*36)*model (twoProg g 2 4 (alpha g 2) (alpha g 4)) 1=4*P g+(-4:K)*L g := by
  norm_num [twoProg,List.replicate_succ,model,alpha,asix,P,L]
  ring

set_option maxHeartbeats 2000000 in
theorem mod_pair25 (g : K) :
    (40320*36)*model (twoProg g 2 5 (alpha g 2) (alpha g 5)) 1=2*P g+(-8:K)*L g := by
  norm_num [twoProg,List.replicate_succ,model,alpha,asix,P,L]
  ring

end RKResearch.Certified.Graded.ShiftedWords
