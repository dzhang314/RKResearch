module

public import RKCert.ReviewedNative.SDIRK8SignedSevenBase1
public import RKCert.ReviewedNative.SDIRK8SignedSevenStamp10
public import RKCert.ReviewedNative.SDIRK8SignedSevenStamp11
public import RKCert.ReviewedNative.SDIRK8SignedSevenStamp12
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.SignedNodal
open ThreeClocks DepthEight.ShortFace DepthEight.LostHead OrientedPencil IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {K : Type*} [Field K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem original_constraint1 (g y : K) : (1+2*y-y^2)*((seqRead g y stamp12)*(seqRead g y base12)-(seqRead g y stamp11)*(seqRead g y base11)+(seqRead g y stamp10)*(seqRead g y base10))=7168*(seqRead g y constraint1) := by
  simp [seqRead,hor10,values,stamp10,stamp11,stamp12,base10,base11,base12,constraint1,IntegerPolyRootReplay.eval]
  ring

theorem scaled_constraint1 (g y : K) : hom g (g*1) y (2*g) (input p1S g y 0) (input p1S g y 1)=
    7168*(seqRead g y constraint1) := by
  unfold hom
  rw [original_base10,original_base11,original_base12,
    original_stamp10,original_stamp11,original_stamp12,original_constraint1]

end RKResearch.Certified.Graded.DepthNine.SignedNodal
