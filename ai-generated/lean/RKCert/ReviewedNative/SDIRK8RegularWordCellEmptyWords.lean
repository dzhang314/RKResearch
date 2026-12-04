module

public import RKCert.ReviewedNative.GradedShiftedWordMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedCell
open ShiftedWords
variable {K : Type*} [Field K]

def vEmptyMM (g u v : K) : K:=40320*u*v*g^2-40320*u*v*g+6720*u*v-20160*u*g^2+20160*u*g-3360*u-20160*v*g^2+20160*v*g-3360*v+13440*g^2-13440*g+2016
set_option maxHeartbeats 1600000 in
theorem rEmptyMM [CharZero K] (g u v : K) : 40320*model [.hop g,.mark u,.mark v,.hop g] 1=vEmptyMM g u v := by
  norm_num [model,vEmptyMM]
  ring

def vEmptyHM (g v : K) : K:=40320*v*g^3-60480*v*g^2+20160*v*g-1680*v-20160*g^3+33600*g^2-11760*g+1008
set_option maxHeartbeats 1600000 in
theorem rEmptyHM [CharZero K] (g v : K) : 40320*model [.hop g,.hop g,.mark v,.hop g] 1=vEmptyHM g v := by
  norm_num [model,vEmptyHM]
  ring

def vEmptyMH (g u : K) : K:=40320*u*g^3-60480*u*g^2+20160*u*g-1680*u-20160*g^3+26880*g^2-8400*g+672
set_option maxHeartbeats 1600000 in
theorem rEmptyMH [CharZero K] (g u : K) : 40320*model [.hop g,.mark u,.hop g,.hop g] 1=vEmptyMH g u := by
  norm_num [model,vEmptyMH]
  ring

def vEmptyHH (g : K) : K:=40320*g^4-80640*g^3+40320*g^2-6720*g+336
set_option maxHeartbeats 1600000 in
theorem rEmptyHH [CharZero K] (g : K) : 40320*model [.hop g,.hop g,.hop g,.hop g] 1=vEmptyHH g := by
  norm_num [model,vEmptyHH]
  ring

end RKResearch.Certified.Graded.DepthEight.MarkedCell
