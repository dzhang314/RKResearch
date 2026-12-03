module

public import RKCert.ReviewedNative.SDIRK8VerticalOriginalWords
public import RKCert.ReviewedNative.IntegerPolyRootReplay
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.VerticalNodes.Phase11
open ShiftedWords CubicReads DepthEight.Accelerated IntegerPolyRootReplay
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 1000000 in
theorem t10 (g : K) : 40320*cells g g g [.hop g] true false=
    eval [0,0,0,0,-48,1344,-13776,67200,-154560,120960] g := by
  norm_num [cells,oneRead,rearList,frontMark,twiceHop,slope,feedCoefficient,model,eval]
  ring

end RKResearch.Certified.Graded.DepthNine.VerticalNodes.Phase11
