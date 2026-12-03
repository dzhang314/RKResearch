module

public import RKCert.ReviewedNative.GradedShiftedWordMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedCell
open ShiftedWords
variable {K : Type*} [Field K]

def vNCCMM (g u v : K) : K := -13440*u*v*g^3+23520*u*v*g^2-8064*u*v*g+672*u*v+10080*u*g^3-18144*u*g^2+6048*u*g-480*u+10080*v*g^3-14112*v*g^2+4256*v*g-320*v-8064*g^3+11424*g^2-3360*g+240

set_option maxHeartbeats 1600000 in
theorem rNCCMM [CharZero K] (g u v : K) : 40320*model [.hop g,.mark u,.hop g,.mark 0,.mark 0,.mark v,.hop g] 1=vNCCMM g u v := by
  norm_num [model,vNCCMM]
  ring

def vNCCHM (g v : K) : K := -13440*v*g^4+33600*v*g^3-18144*v*g^2+3136*v*g-160*v+10080*g^4-26208*g^3+14112*g^2-2400*g+120

set_option maxHeartbeats 1600000 in
theorem rNCCHM [CharZero K] (g v : K) : 40320*model [.hop g,.hop g,.hop g,.mark 0,.mark 0,.mark v,.hop g] 1=vNCCHM g v := by
  norm_num [model,vNCCHM]
  ring

def vNCCMH (g u : K) : K := -13440*u*g^4+26880*u*g^3-12768*u*g^2+2016*u*g-96*u+10080*g^4-16128*g^3+6608*g^2-928*g+40

set_option maxHeartbeats 1600000 in
theorem rNCCMH [CharZero K] (g u : K) : 40320*model [.hop g,.mark u,.hop g,.mark 0,.mark 0,.hop g,.hop g] 1=vNCCMH g u := by
  norm_num [model,vNCCMH]
  ring

def vNCCHH (g : K) : K := -13440*g^5+36960*g^4-24864*g^3+6160*g^2-608*g+20

set_option maxHeartbeats 1600000 in
theorem rNCCHH [CharZero K] (g : K) : 40320*model [.hop g,.hop g,.hop g,.mark 0,.mark 0,.hop g,.hop g] 1=vNCCHH g := by
  norm_num [model,vNCCHH]
  ring

end RKResearch.Certified.Graded.DepthEight.MarkedCell
