module

public import RKCert.ReviewedNative.SDIRK8LostOriginalPolys
public import RKCert.ReviewedNative.SDIRK8LostHeadNormalization
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open IntegerPolyRootReplay
variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
theorem primitiveL (g x : K) : W5 g x=2*hor4 x (values g L) := by
  norm_num [W5,hor4,values,L,eval]
  ring

end RKResearch.Certified.Graded.DepthEight.LostHead
