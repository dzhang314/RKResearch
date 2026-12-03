module

public import RKCert.ReviewedNative.GradedShiftedWordMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedCell
open ShiftedWords
variable {K : Type*} [Field K]

def vCNCMM (g u v : K) : K := -13440*u*v*g^3+18480*u*v*g^2-5712*u*v*g+448*u*v+10080*u*g^3-14112*u*g^2+4256*u*g-320*u+10080*v*g^3-12768*v*g^2+3472*v*g-240*v-8064*g^3+10304*g^2-2720*g+180

set_option maxHeartbeats 1600000 in
theorem rCNCMM [CharZero K] (g u v : K) : 40320*model [.hop g,.mark u,.mark 0,.hop g,.mark 0,.mark v,.hop g] 1=vCNCMM g u v := by
  norm_num [model,vCNCMM]
  ring

def vCNCHM (g v : K) : K := -13440*v*g^4+28560*v*g^3-14448*v*g^2+2408*v*g-120*v+10080*g^4-22176*g^3+11200*g^2-1840*g+90

set_option maxHeartbeats 1600000 in
theorem rCNCHM [CharZero K] (g v : K) : 40320*model [.hop g,.hop g,.mark 0,.hop g,.mark 0,.mark v,.hop g] 1=vCNCHM g v := by
  norm_num [model,vCNCHM]
  ring

def vCNCMH (g u : K) : K := -13440*u*g^4+21840*u*g^3-9408*u*g^2+1400*u*g-64*u+10080*g^4-14784*g^3+5600*g^2-736*g+30

set_option maxHeartbeats 1600000 in
theorem rCNCMH [CharZero K] (g u : K) : 40320*model [.hop g,.mark u,.mark 0,.hop g,.mark 0,.hop g,.hop g] 1=vCNCMH g u := by
  norm_num [model,vCNCMH]
  ring

def vCNCHH (g : K) : K := -13440*g^5+31920*g^4-20160*g^3+4816*g^2-464*g+15

set_option maxHeartbeats 1600000 in
theorem rCNCHH [CharZero K] (g : K) : 40320*model [.hop g,.hop g,.mark 0,.hop g,.mark 0,.hop g,.hop g] 1=vCNCHH g := by
  norm_num [model,vCNCHH]
  ring

end RKResearch.Certified.Graded.DepthEight.MarkedCell
