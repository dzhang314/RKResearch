module

public import RKCert.ReviewedNative.SDIRK8NodalInput1
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.OrdinaryNodal
open ThreeClocks OrientedPencil DepthEight.LostHead DepthEight.ShortFace IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {K : Type*} [Field K]

set_option maxHeartbeats 1100000 in
theorem spacing_minor10 (g y : K) :
    (valQ g y q1_00)*(valQ g y q1_12)-(valQ g y q1_02)*(valQ g y q1_10)=valWide g y minor1_0 := by
  simp [valQ,valWide,hor3,hor10,values,q1_00,q1_02,q1_10,q1_12,minor1_0,IntegerPolyRootReplay.eval]
  ring

set_option maxHeartbeats 1100000 in
theorem spacing_minor11 (g y : K) :
    (valQ g y q1_00)*(valQ g y q1_11)-(valQ g y q1_01)*(valQ g y q1_10)=valWide g y minor1_1 := by
  simp [valQ,valWide,hor3,hor10,values,q1_00,q1_01,q1_10,q1_11,minor1_1,IntegerPolyRootReplay.eval]
  ring

set_option maxHeartbeats 1100000 in
theorem spacing_minor12 (g y : K) :
    (valQ g y q1_01)*(valQ g y q1_12)-(valQ g y q1_02)*(valQ g y q1_11)=valWide g y minor1_2 := by
  simp [valQ,valWide,hor3,hor10,values,q1_01,q1_02,q1_11,q1_12,minor1_2,IntegerPolyRootReplay.eval]
  ring

end RKResearch.Certified.Graded.DepthNine.OrdinaryNodal
