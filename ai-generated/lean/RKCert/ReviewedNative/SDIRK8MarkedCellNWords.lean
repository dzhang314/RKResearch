module

public import RKCert.ReviewedNative.GradedShiftedWordMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedCell
open ShiftedWords
variable {K : Type*} [Field K]

def vNMM (g u v : K) : K := -40320*u*v*g^3+60480*u*v*g^2-20160*u*v*g+1680*u*v+20160*u*g^3-33600*u*g^2+11760*u*g-1008*u+20160*v*g^3-26880*v*g^2+8400*v*g-672*v-13440*g^3+18480*g^2-5712*g+448

set_option maxHeartbeats 1600000 in
theorem rNMM [CharZero K] (g u v : K) : 40320*model [.hop g,.mark u,.hop g,.mark v,.hop g] 1=vNMM g u v := by
  norm_num [model,vNMM]
  ring

def vNHM (g v : K) : K := -40320*v*g^4+80640*v*g^3-40320*v*g^2+6720*v*g-336*v+20160*g^4-47040*g^3+25200*g^2-4368*g+224

set_option maxHeartbeats 1600000 in
theorem rNHM [CharZero K] (g v : K) : 40320*model [.hop g,.hop g,.hop g,.mark v,.hop g] 1=vNHM g v := by
  norm_num [model,vNHM]
  ring

def vNMH (g u : K) : K := -40320*u*g^4+80640*u*g^3-40320*u*g^2+6720*u*g-336*u+20160*g^4-33600*g^3+15120*g^2-2352*g+112

set_option maxHeartbeats 1600000 in
theorem rNMH [CharZero K] (g u : K) : 40320*model [.hop g,.mark u,.hop g,.hop g,.hop g] 1=vNMH g u := by
  norm_num [model,vNMH]
  ring

def vNHH (g : K) : K := -40320*g^5+100800*g^4-67200*g^3+16800*g^2-1680*g+56

set_option maxHeartbeats 1600000 in
theorem rNHH [CharZero K] (g : K) : 40320*model [.hop g,.hop g,.hop g,.hop g,.hop g] 1=vNHH g := by
  norm_num [model,vNHH]
  ring

end RKResearch.Certified.Graded.DepthEight.MarkedCell
