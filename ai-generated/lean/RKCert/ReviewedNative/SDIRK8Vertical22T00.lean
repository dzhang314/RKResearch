module

public import RKCert.ReviewedNative.SDIRK8VerticalOriginalWords
public import RKCert.ReviewedNative.IntegerPolyRootReplay
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.VerticalNodes.Phase22
open ShiftedWords CubicReads DepthEight.Accelerated IntegerPolyRootReplay
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 1000000 in
theorem t00 (g : K) : 40320*cells g (2*g) (2*g) [.hop g] false false=
    eval [0,0,0,0,0,0,0,0,0,0,26880,-322560,967680,-645120] g := by
  norm_num [cells,trace,frontMark,dualMark,twiceHop,slope,feedCoefficient,model,eval]
  ring

end RKResearch.Certified.Graded.DepthNine.VerticalNodes.Phase22
