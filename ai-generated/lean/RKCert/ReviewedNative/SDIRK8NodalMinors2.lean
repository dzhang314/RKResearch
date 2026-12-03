module

public import RKCert.ReviewedNative.SDIRK8NodalInput2
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.OrdinaryNodal
open ThreeClocks OrientedPencil DepthEight.LostHead DepthEight.ShortFace IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {K : Type*} [Field K]

set_option maxHeartbeats 1100000 in
theorem spacing_minor20 (g y : K) :
    (valQ g y q2_00)*(valQ g y q2_12)-(valQ g y q2_02)*(valQ g y q2_10)=valWide g y minor2_0 := by
  simp [valQ,valWide,hor3,hor10,values,q2_00,q2_02,q2_10,q2_12,minor2_0,IntegerPolyRootReplay.eval]
  ring

set_option maxHeartbeats 1100000 in
theorem spacing_minor21 (g y : K) :
    (valQ g y q2_00)*(valQ g y q2_11)-(valQ g y q2_01)*(valQ g y q2_10)=valWide g y minor2_1 := by
  simp [valQ,valWide,hor3,hor10,values,q2_00,q2_01,q2_10,q2_11,minor2_1,IntegerPolyRootReplay.eval]
  ring

set_option maxHeartbeats 1100000 in
theorem spacing_minor22 (g y : K) :
    (valQ g y q2_01)*(valQ g y q2_12)-(valQ g y q2_02)*(valQ g y q2_11)=valWide g y minor2_2 := by
  simp [valQ,valWide,hor3,hor10,values,q2_01,q2_02,q2_11,q2_12,minor2_2,IntegerPolyRootReplay.eval]
  ring

end RKResearch.Certified.Graded.DepthNine.OrdinaryNodal
