module

public import RKCert.ReviewedNative.SDIRK8VerticalOriginalWords
public import RKCert.ReviewedNative.IntegerPolyRootReplay
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.VerticalNodes.Phase22
open ShiftedWords CubicReads DepthEight.Accelerated IntegerPolyRootReplay
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 1000000 in
theorem t11 (g : K) : 40320*cells g (2*g) (2*g) [.hop g] true true=
    eval [-36,2016,-45696,540288,-3489360,11820480,-18446400,9072000] g := by
  norm_num [cells,frontList,rearList,model,eval]
  ring

end RKResearch.Certified.Graded.DepthNine.VerticalNodes.Phase22
