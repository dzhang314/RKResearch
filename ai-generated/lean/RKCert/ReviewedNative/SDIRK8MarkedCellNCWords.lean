module

public import RKCert.ReviewedNative.GradedShiftedWordMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedCell
open ShiftedWords
variable {K : Type*} [Field K]

def vNCMM (g u v : K) : K := -20160*u*v*g^3+33600*u*v*g^2-11760*u*v*g+1008*u*v+13440*u*g^3-23520*u*g^2+8064*u*g-672*u+13440*v*g^3-18480*v*g^2+5712*v*g-448*v-10080*g^3+14112*g^2-4256*g+320

set_option maxHeartbeats 1600000 in
theorem rNCMM [CharZero K] (g u v : K) : 40320*model [.hop g,.mark u,.hop g,.mark 0,.mark v,.hop g] 1=vNCMM g u v := by
  norm_num [model,vNCMM]
  ring

def vNCHM (g v : K) : K := -20160*v*g^4+47040*v*g^3-25200*v*g^2+4368*v*g-224*v+13440*g^4-33600*g^3+18144*g^2-3136*g+160

set_option maxHeartbeats 1600000 in
theorem rNCHM [CharZero K] (g v : K) : 40320*model [.hop g,.hop g,.hop g,.mark 0,.mark v,.hop g] 1=vNCHM g v := by
  norm_num [model,vNCHM]
  ring

def vNCMH (g u : K) : K := -20160*u*g^4+40320*u*g^3-20160*u*g^2+3360*u*g-168*u+13440*g^4-21840*g^3+9408*g^2-1400*g+64

set_option maxHeartbeats 1600000 in
theorem rNCMH [CharZero K] (g u : K) : 40320*model [.hop g,.mark u,.hop g,.mark 0,.hop g,.hop g] 1=vNCMH g u := by
  norm_num [model,vNCMH]
  ring

def vNCHH (g : K) : K := -20160*g^5+53760*g^4-36960*g^3+9408*g^2-952*g+32

set_option maxHeartbeats 1600000 in
theorem rNCHH [CharZero K] (g : K) : 40320*model [.hop g,.hop g,.hop g,.mark 0,.hop g,.hop g] 1=vNCHH g := by
  norm_num [model,vNCHH]
  ring

end RKResearch.Certified.Graded.DepthEight.MarkedCell
