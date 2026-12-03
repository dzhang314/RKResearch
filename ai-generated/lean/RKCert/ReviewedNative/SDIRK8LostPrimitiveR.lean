module

public import RKCert.ReviewedNative.SDIRK8LostOriginalPolys
public import RKCert.ReviewedNative.SDIRK8LostHeadNormalization
public import RKCert.ReviewedNative.SDIRK8LostRPartial0
public import RKCert.ReviewedNative.SDIRK8LostRPartial1
public import RKCert.ReviewedNative.SDIRK8LostRPartial2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open IntegerPolyRootReplay
variable {K : Type*} [Field K]

set_option maxHeartbeats 1600000 in
theorem primitiveR (g x : K) : rTest g (exactTall g x)=28672*hor10 x (values g R) := by
  calc
    _ = fracR0 g x+fracR1 g x+fracR2 g x := by
      rw [←partR0,←partR1,←partR2]
      dsimp only [rTest,exactTall]
      ring
    _ = _ := by
      norm_num [fracR0,fracR1,fracR2,hor10,values,R,eval]
      ring

end RKResearch.Certified.Graded.DepthEight.LostHead
