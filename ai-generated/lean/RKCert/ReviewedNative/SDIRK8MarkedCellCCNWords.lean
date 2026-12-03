module

public import RKCert.ReviewedNative.GradedShiftedWordMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedCell
open ShiftedWords
variable {K : Type*} [Field K]

def vCCNMM (g u v : K) : K := -13440*u*v*g^3+16800*u*v*g^2-4704*u*v*g+336*u*v+10080*u*g^3-12768*u*g^2+3472*u*g-240*u+10080*v*g^3-12096*v*g^2+3024*v*g-192*v-8064*g^3+9744*g^2-2352*g+144

set_option maxHeartbeats 1600000 in
theorem rCCNMM [CharZero K] (g u v : K) : 40320*model [.hop g,.mark u,.mark 0,.mark 0,.hop g,.mark v,.hop g] 1=vCCNMM g u v := by
  norm_num [model,vCCNMM]
  ring

def vCCNHM (g v : K) : K := -13440*v*g^4+26880*v*g^3-12768*v*g^2+2016*v*g-96*v+10080*g^4-20832*g^3+9856*g^2-1536*g+72

set_option maxHeartbeats 1600000 in
theorem rCCNHM [CharZero K] (g v : K) : 40320*model [.hop g,.hop g,.mark 0,.mark 0,.hop g,.mark v,.hop g] 1=vCCNHM g v := by
  norm_num [model,vCCNHM]
  ring

def vCCNMH (g u : K) : K := -13440*u*g^4+20160*u*g^3-8064*u*g^2+1120*u*g-48*u+10080*g^4-14112*g^3+5040*g^2-624*g+24

set_option maxHeartbeats 1600000 in
theorem rCCNMH [CharZero K] (g u : K) : 40320*model [.hop g,.mark u,.mark 0,.mark 0,.hop g,.hop g,.hop g] 1=vCCNMH g u := by
  norm_num [model,vCCNMH]
  ring

def vCCNHH (g : K) : K := -13440*g^5+30240*g^4-18144*g^3+4144*g^2-384*g+12

set_option maxHeartbeats 1600000 in
theorem rCCNHH [CharZero K] (g : K) : 40320*model [.hop g,.hop g,.mark 0,.mark 0,.hop g,.hop g,.hop g] 1=vCCNHH g := by
  norm_num [model,vCCNHH]
  ring

end RKResearch.Certified.Graded.DepthEight.MarkedCell
