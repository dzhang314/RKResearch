module

public import RKCert.ReviewedNative.GradedShiftedWordMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedCell
open ShiftedWords
variable {K : Type*} [Field K]

def vNCNMM (g u v : K) : K := 20160*u*v*g^4-40320*u*v*g^3+20160*u*v*g^2-3360*u*v*g+168*u*v-13440*u*g^4+28560*u*g^3-14448*u*g^2+2408*u*g-120*u-13440*v*g^4+21840*v*g^3-9408*v*g^2+1400*v*g-64*v+10080*g^4-16800*g^3+7224*g^2-1064*g+48

set_option maxHeartbeats 1600000 in
theorem rNCNMM [CharZero K] (g u v : K) : 40320*model [.hop g,.mark u,.hop g,.mark 0,.hop g,.mark v,.hop g] 1=vNCNMM g u v := by
  norm_num [model,vNCNMM]
  ring

def vNCNHM (g v : K) : K := 20160*v*g^5-53760*v*g^4+36960*v*g^3-9408*v*g^2+952*v*g-32*v-13440*g^5+38640*g^4-27216*g^3+7000*g^2-712*g+24

set_option maxHeartbeats 1600000 in
theorem rNCNHM [CharZero K] (g v : K) : 40320*model [.hop g,.hop g,.hop g,.mark 0,.hop g,.mark v,.hop g] 1=vNCNHM g v := by
  norm_num [model,vNCNHM]
  ring

def vNCNMH (g u : K) : K := 20160*u*g^5-47040*u*g^4+30240*u*g^3-7392*u*g^2+728*u*g-24*u-13440*g^5+25200*g^4-13776*g^3+2968*g^2-264*g+8

set_option maxHeartbeats 1600000 in
theorem rNCNMH [CharZero K] (g u : K) : 40320*model [.hop g,.mark u,.hop g,.mark 0,.hop g,.hop g,.hop g] 1=vNCNMH g u := by
  norm_num [model,vNCNMH]
  ring

def vNCNHH (g : K) : K := 20160*g^6-60480*g^5+50400*g^4-16800*g^3+2520*g^2-168*g+4

set_option maxHeartbeats 1600000 in
theorem rNCNHH [CharZero K] (g : K) : 40320*model [.hop g,.hop g,.hop g,.mark 0,.hop g,.hop g,.hop g] 1=vNCNHH g := by
  norm_num [model,vNCNHH]
  ring

end RKResearch.Certified.Graded.DepthEight.MarkedCell
