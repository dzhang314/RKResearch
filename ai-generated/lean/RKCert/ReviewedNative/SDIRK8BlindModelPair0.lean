module

public import RKCert.ReviewedNative.SDIRK8BlindProductFile
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts.Models
variable {K : Type*} [Field K] [CharZero K]

def fQ000 (g x : K) : K := (((15+(x*((-35)+(x*21))))+(g*(((-140)+(x*(336+(x*(-210)))))+(g*((420+(x*((-1050)+(x*700))))+(g*(((-420)+(x*(1120+(x*(-840)))))+(g*(140+(x*((-420)+(x*420))))))))))))*(1/420))

set_option maxHeartbeats 2000000 in
theorem eqQ000 (g x : K) : ShiftedProbes.pairTrace (cutWord g x) (cutWord g x) (signedWord g 0)=fQ000 g x := by
  norm_num [fQ000,ShiftedProbes.pairTrace,ShiftedProbes.expand,ShiftedWords.model,tallWord,cutWord,signedWord,run3,from2,ShiftedWords.markCode,List.replicate_succ]
  ring

def fQ010 (g x : K) : K := (((30+(x*(-35)))+(g*(((-455)+(x*546))+(g*((2352+(x*(-2940)))+(g*(((-5040)+(x*6720))+(g*((4200+(x*(-6300)))+(g*((-1260)+(x*2520))))))))))))*(1/2520))

set_option maxHeartbeats 2000000 in
theorem eqQ010 (g x : K) : ShiftedProbes.pairTrace (cutWord g x) (tallWord g) (signedWord g 0)=fQ010 g x := by
  norm_num [fQ010,ShiftedProbes.pairTrace,ShiftedProbes.expand,ShiftedWords.model,tallWord,cutWord,signedWord,run3,from2,ShiftedWords.markCode,List.replicate_succ]
  ring

def fQ110 (g _x : K) : K := ((5+(g*((-105)+(g*(819+(g*((-2940)+(g*(5040+(g*((-3780)+(g*1260))))))))))))*(1/1260))

set_option maxHeartbeats 2000000 in
theorem eqQ110 (g x : K) : ShiftedProbes.pairTrace (tallWord g) (tallWord g) (signedWord g 0)=fQ110 g x := by
  norm_num [fQ110,ShiftedProbes.pairTrace,ShiftedProbes.expand,ShiftedWords.model,tallWord,cutWord,signedWord,run3,from2,ShiftedWords.markCode,List.replicate_succ]
  ring

end RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts.Models
