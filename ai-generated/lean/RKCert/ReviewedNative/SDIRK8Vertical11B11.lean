module

public import RKCert.ReviewedNative.SDIRK8VerticalOriginalWords
public import RKCert.ReviewedNative.IntegerPolyRootReplay
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.VerticalNodes.Phase11
open ShiftedWords CubicReads DepthEight.Accelerated IntegerPolyRootReplay
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 1000000 in
theorem b11 (g : K) : 40320*cells g g g [] true true=
    eval [-288,8064,-92736,564480,-1780800,2661120,-1451520] g := by
  norm_num [cells,frontList,rearList,model,eval]
  ring

end RKResearch.Certified.Graded.DepthNine.VerticalNodes.Phase11
