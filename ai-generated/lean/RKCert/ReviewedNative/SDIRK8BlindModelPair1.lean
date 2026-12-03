module

public import RKCert.ReviewedNative.SDIRK8BlindProductFile
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts.Models
variable {K : Type*} [Field K] [CharZero K]

def fQ001 (g x : K) : K := ((((-15)+(x*(40+(x*(-28)))))+(g*((280+(x*((-728)+(x*504))))+(g*(((-1680)+(x*(4368+(x*(-3080)))))+(g*((4032+(x*((-10640)+(x*7840))))+(g*(((-3640)+(x*(10080+(x*(-8400)))))+(g*(1120+(x*((-3360)+(x*3360))))))))))))))*(1/3360))

set_option maxHeartbeats 2000000 in
theorem eqQ001 (g x : K) : ShiftedProbes.pairTrace (cutWord g x) (cutWord g x) (signedWord g 1)=fQ001 g x := by
  norm_num [fQ001,ShiftedProbes.pairTrace,ShiftedProbes.expand,ShiftedWords.model,tallWord,cutWord,signedWord,run3,from2,ShiftedWords.markCode,List.replicate_succ]
  ring

def fQ011 (g x : K) : K := ((((-15)+(x*20))+(g*((380+(x*(-504)))+(g*(((-3388)+(x*4536))+(g*((13440+(x*(-18480)))+(g*(((-24360)+(x*35280))+(g*((18480+(x*(-30240)))+(g*((-5040)+(x*10080))))))))))))))*(1/10080))

set_option maxHeartbeats 2000000 in
theorem eqQ011 (g x : K) : ShiftedProbes.pairTrace (cutWord g x) (tallWord g) (signedWord g 1)=fQ011 g x := by
  norm_num [fQ011,ShiftedProbes.pairTrace,ShiftedProbes.expand,ShiftedWords.model,tallWord,cutWord,signedWord,run3,from2,ShiftedWords.markCode,List.replicate_succ]
  ring

def fQ111 (g _x : K) : K := (((-5)+(g*(160+(g*((-1932)+(g*(11256+(g*((-33600)+(g*(50400+(g*((-35280)+(g*10080))))))))))))))*(1/10080))

set_option maxHeartbeats 2000000 in
theorem eqQ111 (g x : K) : ShiftedProbes.pairTrace (tallWord g) (tallWord g) (signedWord g 1)=fQ111 g x := by
  norm_num [fQ111,ShiftedProbes.pairTrace,ShiftedProbes.expand,ShiftedWords.model,tallWord,cutWord,signedWord,run3,from2,ShiftedWords.markCode,List.replicate_succ]
  ring

end RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts.Models
