module

public import RKCert.ReviewedNative.SDIRK8OneEndedLossConditions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open ShiftedWords Accelerated CubicReads
variable {K : Type*} [Field K] [CharZero K]

def W5 (g x : K) : K := (-4+g*(160+g*(-2240+g*(13440+g*(-33600+g*(26880))))))+x*((10+g*(-432+g*(6720+g*(-47040+g*(151200+g*(-201600+g*(80640)))))))+x*((-8+g*(400+g*(-7392+g*(63840+g*(-268800+g*(524160+g*(-403200+g*(80640))))))))+x*((2+g*(-112+g*(2352+g*(-23520+g*(117600+g*(-282240+g*(282240+g*(-80640)))))))))))

set_option maxHeartbeats 2400000 in
theorem tall5 (g x : K) :
    80640*(origins g (seed g (g*x) [])).e=g^3*W5 g x := by
  change 80640*scan [.hop g,.hop g,.hop g,.hop g,.hop g] (seed g (g*x) []) 0=_
  rw [←read_scan]
  norm_num [oneRead,frontMark,twiceHop,model,slope,feedCoefficient,W5]
  ring

end RKResearch.Certified.Graded.DepthEight.LostHead
