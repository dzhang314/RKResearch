module

public import RKCert.ReviewedNative.GradedShiftedWordMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedCell
open ShiftedWords
variable {K : Type*} [Field K]

def vNNCMM (g u v : K) : K := 20160*u*v*g^4-47040*u*v*g^3+25200*u*v*g^2-4368*u*v*g+224*u*v-13440*u*g^4+33600*u*g^3-18144*u*g^2+3136*u*g-160*u-13440*v*g^4+23520*v*g^3-10752*v*g^2+1680*v*g-80*v+10080*g^4-18144*g^3+8288*g^2-1280*g+60

set_option maxHeartbeats 1600000 in
theorem rNNCMM [CharZero K] (g u v : K) : 40320*model [.hop g,.mark u,.hop g,.hop g,.mark 0,.mark v,.hop g] 1=vNNCMM g u v := by
  norm_num [model,vNNCMM]
  ring

def vNNCHM (g v : K) : K := 20160*v*g^5-60480*v*g^4+43680*v*g^3-11424*v*g^2+1176*v*g-40*v-13440*g^5+43680*g^4-32256*g^3+8512*g^2-880*g+30

set_option maxHeartbeats 1600000 in
theorem rNNCHM [CharZero K] (g v : K) : 40320*model [.hop g,.hop g,.hop g,.hop g,.mark 0,.mark v,.hop g] 1=vNNCHM g v := by
  norm_num [model,vNNCHM]
  ring

def vNNCMH (g u : K) : K := 20160*u*g^5-53760*u*g^4+36960*u*g^3-9408*u*g^2+952*u*g-32*u-13440*g^5+26880*g^4-15456*g^3+3472*g^2-320*g+10

set_option maxHeartbeats 1600000 in
theorem rNNCMH [CharZero K] (g u : K) : 40320*model [.hop g,.mark u,.hop g,.hop g,.mark 0,.hop g,.hop g] 1=vNNCMH g u := by
  norm_num [model,vNNCMH]
  ring

def vNNCHH (g : K) : K := 20160*g^6-67200*g^5+58800*g^4-20160*g^3+3080*g^2-208*g+5

set_option maxHeartbeats 1600000 in
theorem rNNCHH [CharZero K] (g : K) : 40320*model [.hop g,.hop g,.hop g,.hop g,.mark 0,.hop g,.hop g] 1=vNNCHH g := by
  norm_num [model,vNNCHH]
  ring

end RKResearch.Certified.Graded.DepthEight.MarkedCell
