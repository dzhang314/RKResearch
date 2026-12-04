module

public import RKCert.ReviewedNative.GradedShiftedWordMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedCell
open ShiftedWords
variable {K : Type*} [Field K]

def vCCMM (g u v : K) : K:=13440*u*v*g^2-13440*u*v*g+2016*u*v-10080*u*g^2+10080*u*g-1344*u-10080*v*g^2+10080*v*g-1344*v+8064*g^2-8064*g+960
set_option maxHeartbeats 1600000 in
theorem rCCMM [CharZero K] (g u v : K) : 40320*model [.hop g,.mark u,.mark 0,.mark 0,.mark v,.hop g] 1=vCCMM g u v := by
  norm_num [model,vCCMM]
  ring

def vCCHM (g v : K) : K:=13440*v*g^3-23520*v*g^2+8064*v*g-672*v-10080*g^3+18144*g^2-6048*g+480
set_option maxHeartbeats 1600000 in
theorem rCCHM [CharZero K] (g v : K) : 40320*model [.hop g,.hop g,.mark 0,.mark 0,.mark v,.hop g] 1=vCCHM g v := by
  norm_num [model,vCCHM]
  ring

def vCCMH (g u : K) : K:=13440*u*g^3-16800*u*g^2+4704*u*g-336*u-10080*g^3+12096*g^2-3024*g+192
set_option maxHeartbeats 1600000 in
theorem rCCMH [CharZero K] (g u : K) : 40320*model [.hop g,.mark u,.mark 0,.mark 0,.hop g,.hop g] 1=vCCMH g u := by
  norm_num [model,vCCMH]
  ring

def vCCHH (g : K) : K:=13440*g^4-26880*g^3+12768*g^2-2016*g+96
set_option maxHeartbeats 1600000 in
theorem rCCHH [CharZero K] (g : K) : 40320*model [.hop g,.hop g,.mark 0,.mark 0,.hop g,.hop g] 1=vCCHH g := by
  norm_num [model,vCCHH]
  ring

end RKResearch.Certified.Graded.DepthEight.MarkedCell
