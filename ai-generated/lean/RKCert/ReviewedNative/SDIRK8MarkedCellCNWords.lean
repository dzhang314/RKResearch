module

public import RKCert.ReviewedNative.GradedShiftedWordMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedCell
open ShiftedWords
variable {K : Type*} [Field K]

def vCNMM (g u v : K) : K := -20160*u*v*g^3+26880*u*v*g^2-8400*u*v*g+672*u*v+13440*u*g^3-18480*u*g^2+5712*u*g-448*u+13440*v*g^3-16800*v*g^2+4704*v*g-336*v-10080*g^3+12768*g^2-3472*g+240

set_option maxHeartbeats 1600000 in
theorem rCNMM [CharZero K] (g u v : K) : 40320*model [.hop g,.mark u,.mark 0,.hop g,.mark v,.hop g] 1=vCNMM g u v := by
  norm_num [model,vCNMM]
  ring

def vCNHM (g v : K) : K := -20160*v*g^4+40320*v*g^3-20160*v*g^2+3360*v*g-168*v+13440*g^4-28560*g^3+14448*g^2-2408*g+120

set_option maxHeartbeats 1600000 in
theorem rCNHM [CharZero K] (g v : K) : 40320*model [.hop g,.hop g,.mark 0,.hop g,.mark v,.hop g] 1=vCNHM g v := by
  norm_num [model,vCNHM]
  ring

def vCNMH (g u : K) : K := -20160*u*g^4+33600*u*g^3-15120*u*g^2+2352*u*g-112*u+13440*g^4-20160*g^3+8064*g^2-1120*g+48

set_option maxHeartbeats 1600000 in
theorem rCNMH [CharZero K] (g u : K) : 40320*model [.hop g,.mark u,.mark 0,.hop g,.hop g,.hop g] 1=vCNMH g u := by
  norm_num [model,vCNMH]
  ring

def vCNHH (g : K) : K := -20160*g^5+47040*g^4-30240*g^3+7392*g^2-728*g+24

set_option maxHeartbeats 1600000 in
theorem rCNHH [CharZero K] (g : K) : 40320*model [.hop g,.hop g,.mark 0,.hop g,.hop g,.hop g] 1=vCNHH g := by
  norm_num [model,vCNHH]
  ring

end RKResearch.Certified.Graded.DepthEight.MarkedCell
