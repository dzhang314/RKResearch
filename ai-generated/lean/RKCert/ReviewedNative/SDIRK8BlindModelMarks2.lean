module

public import RKCert.ReviewedNative.SDIRK8BlindProductFile
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts.Models
variable {K : Type*} [Field K] [CharZero K]

def fM02 (g x : K) : K := (((4+(x*((-25)+(x*60))))+(g*(((-15)+(x*(80+(x*(-180)))))+(g*((20+(x*((-90)+(x*180))))+(g*(30+(x*(-60)))))))))*(1/120))

set_option maxHeartbeats 2000000 in
theorem eqM02 (g x : K) : markModel (markList g x (zThree g x) 0 2)=fM02 g x := by
  norm_num [fM02,markModel,markList,zThree,ShiftedWords.model,List.replicate_succ]
  ring

def fM12 (g x : K) : K := (((2+(x*((-10)+(x*15))))+(g*(((-14)+(x*(70+(x*(-120)))))+(g*((35+(x*((-160)+(x*270))))+(g*((0+(x*(60+(x*(-180)))))+(g*((-30)+(x*60))))))))))*(1/120))

set_option maxHeartbeats 2000000 in
theorem eqM12 (g x : K) : markModel (markList g x (zThree g x) 1 2)=fM12 g x := by
  norm_num [fM12,markModel,markList,zThree,ShiftedWords.model,List.replicate_succ]
  ring

def fM22 (g x : K) : K := (((8+(x*((-35)+(x*42))))+(g*(((-77)+(x*(336+(x*(-420)))))+(g*((294+(x*((-1260)+(x*1680))))+(g*(((-280)+(x*(1540+(x*(-2520)))))+(g*(((-140)+(x*((-210)+(x*1260))))+(g*(210+(x*(-420)))))))))))))*(1/840))

set_option maxHeartbeats 2000000 in
theorem eqM22 (g x : K) : markModel (markList g x (zThree g x) 2 2)=fM22 g x := by
  norm_num [fM22,markModel,markList,zThree,ShiftedWords.model,List.replicate_succ]
  ring

end RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts.Models
