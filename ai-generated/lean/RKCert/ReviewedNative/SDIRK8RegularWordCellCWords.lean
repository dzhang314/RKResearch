module

public import RKCert.ReviewedNative.GradedShiftedWordMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedCell
open ShiftedWords
variable {K : Type*} [Field K]

def vCMM (g u v : K) : K:=20160*u*v*g^2-20160*u*v*g+3360*u*v-13440*u*g^2+13440*u*g-2016*u-13440*v*g^2+13440*v*g-2016*v+10080*g^2-10080*g+1344
set_option maxHeartbeats 1600000 in
theorem rCMM [CharZero K] (g u v : K) : 40320*model [.hop g,.mark u,.mark 0,.mark v,.hop g] 1=vCMM g u v := by
  norm_num [model,vCMM]
  ring

def vCHM (g v : K) : K:=20160*v*g^3-33600*v*g^2+11760*v*g-1008*v-13440*g^3+23520*g^2-8064*g+672
set_option maxHeartbeats 1600000 in
theorem rCHM [CharZero K] (g v : K) : 40320*model [.hop g,.hop g,.mark 0,.mark v,.hop g] 1=vCHM g v := by
  norm_num [model,vCHM]
  ring

def vCMH (g u : K) : K:=20160*u*g^3-26880*u*g^2+8400*u*g-672*u-13440*g^3+16800*g^2-4704*g+336
set_option maxHeartbeats 1600000 in
theorem rCMH [CharZero K] (g u : K) : 40320*model [.hop g,.mark u,.mark 0,.hop g,.hop g] 1=vCMH g u := by
  norm_num [model,vCMH]
  ring

def vCHH (g : K) : K:=20160*g^4-40320*g^3+20160*g^2-3360*g+168
set_option maxHeartbeats 1600000 in
theorem rCHH [CharZero K] (g : K) : 40320*model [.hop g,.hop g,.mark 0,.hop g,.hop g] 1=vCHH g := by
  norm_num [model,vCHH]
  ring

end RKResearch.Certified.Graded.DepthEight.MarkedCell
