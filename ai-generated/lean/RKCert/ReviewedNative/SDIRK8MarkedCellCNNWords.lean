module

public import RKCert.ReviewedNative.GradedShiftedWordMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedCell
open ShiftedWords
variable {K : Type*} [Field K]

def vCNNMM (g u v : K) : K := 20160*u*v*g^4-33600*u*v*g^3+15120*u*v*g^2-2352*u*v*g+112*u*v-13440*u*g^4+23520*u*g^3-10752*u*g^2+1680*u*g-80*u-13440*v*g^4+20160*v*g^3-8064*v*g^2+1120*v*g-48*v+10080*g^4-15456*g^3+6160*g^2-848*g+36

set_option maxHeartbeats 1600000 in
theorem rCNNMM [CharZero K] (g u v : K) : 40320*model [.hop g,.mark u,.mark 0,.hop g,.hop g,.mark v,.hop g] 1=vCNNMM g u v := by
  norm_num [model,vCNNMM]
  ring

def vCNNHM (g v : K) : K := 20160*v*g^5-47040*v*g^4+30240*v*g^3-7392*v*g^2+728*v*g-24*v-13440*g^5+33600*g^4-22176*g^3+5488*g^2-544*g+18

set_option maxHeartbeats 1600000 in
theorem rCNNHM [CharZero K] (g v : K) : 40320*model [.hop g,.hop g,.mark 0,.hop g,.hop g,.mark v,.hop g] 1=vCNNHM g v := by
  norm_num [model,vCNNHM]
  ring

def vCNNMH (g u : K) : K := 20160*u*g^5-40320*u*g^4+23520*u*g^3-5376*u*g^2+504*u*g-16*u-13440*g^5+23520*g^4-12096*g^3+2464*g^2-208*g+6

set_option maxHeartbeats 1600000 in
theorem rCNNMH [CharZero K] (g u : K) : 40320*model [.hop g,.mark u,.mark 0,.hop g,.hop g,.hop g,.hop g] 1=vCNNMH g u := by
  norm_num [model,vCNNMH]
  ring

def vCNNHH (g : K) : K := 20160*g^6-53760*g^5+42000*g^4-13440*g^3+1960*g^2-128*g+3

set_option maxHeartbeats 1600000 in
theorem rCNNHH [CharZero K] (g : K) : 40320*model [.hop g,.hop g,.mark 0,.hop g,.hop g,.hop g,.hop g] 1=vCNNHH g := by
  norm_num [model,vCNNHH]
  ring

end RKResearch.Certified.Graded.DepthEight.MarkedCell
