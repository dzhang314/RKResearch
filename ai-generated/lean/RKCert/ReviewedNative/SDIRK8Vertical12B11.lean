module

public import RKCert.ReviewedNative.SDIRK8VerticalOriginalWords
public import RKCert.ReviewedNative.IntegerPolyRootReplay
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.VerticalNodes.Phase12
open ShiftedWords CubicReads DepthEight.Accelerated IntegerPolyRootReplay
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 1000000 in
theorem b11 (g : K) : 40320*cells g g (2*g) [] true true=
    eval [-288,10080,-141120,1008000,-3635520,6108480,-3628800] g := by
  norm_num [cells,frontList,rearList,model,eval]
  ring

end RKResearch.Certified.Graded.DepthNine.VerticalNodes.Phase12
