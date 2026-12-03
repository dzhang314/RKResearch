module

public import RKCert.ReviewedNative.SDIRK8BlindProductFile
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts.Models
variable {K : Type*} [Field K] [CharZero K]

def fM04 (g x : K) : K := (((4+(x*((-35)+(x*126))))+(g*(((-21)+(x*(168+(x*(-630)))))+(g*((42+(x*((-315)+(x*1260))))+(g*(((-35)+(x*(280+(x*(-1260)))))+(g*((0+(x*((-105)+(x*630))))+(g*(105+(x*(-210)))))))))))))*(1/420))

set_option maxHeartbeats 2000000 in
theorem eqM04 (g x : K) : markModel (markList g x (zThree g x) 0 4)=fM04 g x := by
  norm_num [fM04,markModel,markList,zThree,ShiftedWords.model,List.replicate_succ]
  ring

def fM14 (g x : K) : K := (((3+(x*((-20)+(x*42))))+(g*(((-28)+(x*(196+(x*(-504)))))+(g*((98+(x*((-672)+(x*1890))))+(g*(((-168)+(x*(1120+(x*(-3360)))))+(g*((140+(x*((-980)+(x*3150))))+(g*((140+(x*(0+(x*(-1260)))))+(g*((-210)+(x*420))))))))))))))*(1/840))

set_option maxHeartbeats 2000000 in
theorem eqM14 (g x : K) : markModel (markList g x (zThree g x) 1 4)=fM14 g x := by
  norm_num [fM14,markModel,markList,zThree,ShiftedWords.model,List.replicate_succ]
  ring

def fM24 (g x : K) : K := (((8+(x*((-45)+(x*72))))+(g*(((-99)+(x*(576+(x*(-1008)))))+(g*((504+(x*((-3024)+(x*6048))))+(g*(((-1344)+(x*(8064+(x*(-17640)))))+(g*((2016+(x*((-11970)+(x*27720))))+(g*(((-630)+(x*(7560+(x*(-22680)))))+(g*(((-1680)+(x*(1260+(x*7560))))+(g*(1260+(x*(-2520)))))))))))))))))*(1/5040))

set_option maxHeartbeats 2000000 in
theorem eqM24 (g x : K) : markModel (markList g x (zThree g x) 2 4)=fM24 g x := by
  norm_num [fM24,markModel,markList,zThree,ShiftedWords.model,List.replicate_succ]
  ring

end RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts.Models
