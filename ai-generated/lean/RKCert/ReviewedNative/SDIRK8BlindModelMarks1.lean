module

public import RKCert.ReviewedNative.SDIRK8BlindProductFile
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts.Models
variable {K : Type*} [Field K] [CharZero K]

def fM01 (g x : K) : K := ((((-1)+(x*(5+(x*(-9)))))+(g*((3+(x*((-12)+(x*18))))+(g*(3+(x*(-6)))))))*(1/12))

set_option maxHeartbeats 2000000 in
theorem eqM01 (g x : K) : markModel (markList g x (zThree g x) 0 1)=fM01 g x := by
  norm_num [fM01,markModel,markList,zThree,ShiftedWords.model,List.replicate_succ]
  ring

def fM11 (g x : K) : K := ((((-6)+(x*(25+(x*(-30)))))+(g*((35+(x*((-140)+(x*180))))+(g*(((-10)+(x*(90+(x*(-180)))))+(g*((-30)+(x*60))))))))*(1/120))

set_option maxHeartbeats 2000000 in
theorem eqM11 (g x : K) : markModel (markList g x (zThree g x) 1 1)=fM11 g x := by
  norm_num [fM11,markModel,markList,zThree,ShiftedWords.model,List.replicate_succ]
  ring

def fM21 (g x : K) : K := ((((-4)+(x*(15+(x*(-15)))))+(g*((33+(x*((-120)+(x*120))))+(g*(((-45)+(x*(210+(x*(-270)))))+(g*(((-10)+(x*((-60)+(x*180))))+(g*(30+(x*(-60)))))))))))*(1/120))

set_option maxHeartbeats 2000000 in
theorem eqM21 (g x : K) : markModel (markList g x (zThree g x) 2 1)=fM21 g x := by
  norm_num [fM21,markModel,markList,zThree,ShiftedWords.model,List.replicate_succ]
  ring

end RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts.Models
