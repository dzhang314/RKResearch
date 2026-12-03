module

public import RKCert.ReviewedNative.SDIRK8SignedSevenBase2
public import RKCert.ReviewedNative.SDIRK8SignedSevenStamp20
public import RKCert.ReviewedNative.SDIRK8SignedSevenStamp21
public import RKCert.ReviewedNative.SDIRK8SignedSevenStamp22
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.SignedNodal
open ThreeClocks DepthEight.ShortFace DepthEight.LostHead OrientedPencil IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {K : Type*} [Field K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem original_constraint2 (g y : K) : (1+2*y-y^2)*((seqRead g y stamp22)*(seqRead g y base22)-(seqRead g y stamp21)*(seqRead g y base21)+(seqRead g y stamp20)*(seqRead g y base20))=3211264*(seqRead g y constraint2) := by
  simp [seqRead,hor10,values,stamp20,stamp21,stamp22,base20,base21,base22,constraint2,IntegerPolyRootReplay.eval]
  ring

theorem scaled_constraint2 (g y : K) : hom g (g*2) y g (input p2S g y 0) (input p2S g y 1)=
    3211264*(seqRead g y constraint2) := by
  unfold hom
  rw [original_base20,original_base21,original_base22,
    original_stamp20,original_stamp21,original_stamp22,original_constraint2]

end RKResearch.Certified.Graded.DepthNine.SignedNodal
