module

public import RKCert.ReviewedNative.SDIRK8VerticalOriginalWords
public import RKCert.ReviewedNative.IntegerPolyRootReplay
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.VerticalNodes.Phase21
open ShiftedWords CubicReads DepthEight.Accelerated IntegerPolyRootReplay
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 1000000 in
theorem b10 (g : K) : 40320*cells g (2*g) g [] true false=
    eval [0,0,0,0,0,-8064,120960,-618240,1370880,-967680] g := by
  norm_num [cells,oneRead,rearList,frontMark,twiceHop,slope,feedCoefficient,model,eval]
  ring

end RKResearch.Certified.Graded.DepthNine.VerticalNodes.Phase21
