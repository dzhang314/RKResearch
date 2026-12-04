module

public import RKCert.ReviewedNative.GradedShiftedWordMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedCell
open ShiftedWords
variable {K : Type*} [Field K]

def vCCCMM (g u v : K) : K:=10080*u*v*g^2-10080*u*v*g+1344*u*v-8064*u*g^2+8064*u*g-960*u-8064*v*g^2+8064*v*g-960*v+6720*g^2-6720*g+720
set_option maxHeartbeats 1600000 in
theorem rCCCMM [CharZero K] (g u v : K) : 40320*model [.hop g,.mark u,.mark 0,.mark 0,.mark 0,.mark v,.hop g] 1=vCCCMM g u v := by
  norm_num [model,vCCCMM]
  ring

def vCCCHM (g v : K) : K:=10080*v*g^3-18144*v*g^2+6048*v*g-480*v-8064*g^3+14784*g^2-4800*g+360
set_option maxHeartbeats 1600000 in
theorem rCCCHM [CharZero K] (g v : K) : 40320*model [.hop g,.hop g,.mark 0,.mark 0,.mark 0,.mark v,.hop g] 1=vCCCHM g v := by
  norm_num [model,vCCCHM]
  ring

def vCCCMH (g u : K) : K:=10080*u*g^3-12096*u*g^2+3024*u*g-192*u-8064*g^3+9408*g^2-2112*g+120
set_option maxHeartbeats 1600000 in
theorem rCCCMH [CharZero K] (g u : K) : 40320*model [.hop g,.mark u,.mark 0,.mark 0,.mark 0,.hop g,.hop g] 1=vCCCMH g u := by
  norm_num [model,vCCCMH]
  ring

def vCCCHH (g : K) : K:=10080*g^4-20160*g^3+9072*g^2-1344*g+60
set_option maxHeartbeats 1600000 in
theorem rCCCHH [CharZero K] (g : K) : 40320*model [.hop g,.hop g,.mark 0,.mark 0,.mark 0,.hop g,.hop g] 1=vCCCHH g := by
  norm_num [model,vCCCHH]
  ring

end RKResearch.Certified.Graded.DepthEight.MarkedCell
