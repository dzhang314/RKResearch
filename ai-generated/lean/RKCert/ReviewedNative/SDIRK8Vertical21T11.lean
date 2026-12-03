module

public import RKCert.ReviewedNative.SDIRK8VerticalOriginalWords
public import RKCert.ReviewedNative.IntegerPolyRootReplay
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.VerticalNodes.Phase21
open ShiftedWords CubicReads DepthEight.Accelerated IntegerPolyRootReplay
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 1000000 in
theorem t11 (g : K) : 40320*cells g (2*g) g [.hop g] true true=
    eval [-36,1728,-33600,342720,-1916880,5671680,-7922880,3628800] g := by
  norm_num [cells,frontList,rearList,model,eval]
  ring

end RKResearch.Certified.Graded.DepthNine.VerticalNodes.Phase21
