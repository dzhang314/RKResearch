module

public import RKCert.ReviewedNative.SDIRK8BlindProductFile
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts.Models
variable {K : Type*} [Field K] [CharZero K]

def fM03 (g x : K) : K := ((((-2)+(x*(15+(x*(-45)))))+(g*((9+(x*((-60)+(x*180))))+(g*(((-15)+(x*(90+(x*(-270)))))+(g*((10+(x*((-60)+(x*180))))+(g*(30+(x*(-60)))))))))))*(1/120))

set_option maxHeartbeats 2000000 in
theorem eqM03 (g x : K) : markModel (markList g x (zThree g x) 0 3)=fM03 g x := by
  norm_num [fM03,markModel,markList,zThree,ShiftedWords.model,List.replicate_succ]
  ring

def fM13 (g x : K) : K := ((((-6)+(x*(35+(x*(-63)))))+(g*((49+(x*((-294)+(x*630))))+(g*(((-147)+(x*(840+(x*(-1890)))))+(g*((210+(x*((-1120)+(x*2520))))+(g*((70+(x*(210+(x*(-1260)))))+(g*((-210)+(x*420))))))))))))*(1/840))

set_option maxHeartbeats 2000000 in
theorem eqM13 (g x : K) : markModel (markList g x (zThree g x) 1 3)=fM13 g x := by
  norm_num [fM13,markModel,markList,zThree,ShiftedWords.model,List.replicate_succ]
  ring

def fM23 (g x : K) : K := ((((-1)+(x*(5+(x*(-7)))))+(g*((11+(x*((-56)+(x*84))))+(g*(((-49)+(x*(252+(x*(-420)))))+(g*((112+(x*((-560)+(x*980))))+(g*(((-70)+(x*(490+(x*(-1050)))))+(g*(((-70)+(x*(0+(x*420))))+(g*(70+(x*(-140)))))))))))))))*(1/280))

set_option maxHeartbeats 2000000 in
theorem eqM23 (g x : K) : markModel (markList g x (zThree g x) 2 3)=fM23 g x := by
  norm_num [fM23,markModel,markList,zThree,ShiftedWords.model,List.replicate_succ]
  ring

end RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts.Models
