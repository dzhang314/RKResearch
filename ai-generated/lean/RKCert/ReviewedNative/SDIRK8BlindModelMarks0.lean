module

public import RKCert.ReviewedNative.SDIRK8BlindProductFile
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts.Models
variable {K : Type*} [Field K] [CharZero K]

def fM00 (g x : K) : K := (((4+(x*((-15)+(x*18))))+(g*(3+(x*(-6)))))*(1/12))

set_option maxHeartbeats 2000000 in
theorem eqM00 (g x : K) : markModel (markList g x (zThree g x) 0 0)=fM00 g x := by
  norm_num [fM00,markModel,markList,zThree,ShiftedWords.model,List.replicate_succ]
  ring

def fM10 (g x : K) : K := (((3+(x*((-10)+(x*9))))+(g*(((-2)+(x*(12+(x*(-18)))))+(g*((-3)+(x*6))))))*(1/12))

set_option maxHeartbeats 2000000 in
theorem eqM10 (g x : K) : markModel (markList g x (zThree g x) 1 0)=fM10 g x := by
  norm_num [fM10,markModel,markList,zThree,ShiftedWords.model,List.replicate_succ]
  ring

def fM20 (g x : K) : K := (((8+(x*((-25)+(x*20))))+(g*(((-15)+(x*(60+(x*(-60)))))+(g*((0+(x*((-30)+(x*60))))+(g*(10+(x*(-20)))))))))*(1/40))

set_option maxHeartbeats 2000000 in
theorem eqM20 (g x : K) : markModel (markList g x (zThree g x) 2 0)=fM20 g x := by
  norm_num [fM20,markModel,markList,zThree,ShiftedWords.model,List.replicate_succ]
  ring

end RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts.Models
