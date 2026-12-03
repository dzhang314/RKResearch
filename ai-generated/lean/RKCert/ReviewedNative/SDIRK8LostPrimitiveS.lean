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
theorem primitiveS (g x : K) : sTest (exactTall g x)=28672*hor10 x (values g S) := by
  norm_num [sTest,exactTall,W1,W2,W3,W4,hor10,values,S,eval]
  ring

end RKResearch.Certified.Graded.DepthEight.LostHead
