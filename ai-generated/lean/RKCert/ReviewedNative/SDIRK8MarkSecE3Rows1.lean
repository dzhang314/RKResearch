module

public import RKCert.ReviewedNative.SDIRK8MarkSecE3Data

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
variable {K : Type*} [Field K]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedE3Row4 : equalCheck 260740604970814219042361048116400404614587954389239840081425977517360806369707098391474864128 (wordRow (lin 3) uE3 pE3 vE3 4) (.atom [])=true := by decide

theorem actualE3Row4 (g : K) : rowValue (values g (lin 3)) (values g uE3) (values g pE3) (values g vE3) 4=0 :=
  (rowSpec4 g (lin 3) uE3 pE3 vE3).symm.trans (eq_of_packed g packedE3Row4)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedE3Row5 : equalCheck 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512 (wordRow (lin 3) uE3 pE3 vE3 5) (.atom [])=true := by decide

theorem actualE3Row5 (g : K) : rowValue (values g (lin 3)) (values g uE3) (values g pE3) (values g vE3) 5=0 :=
  (rowSpec5 g (lin 3) uE3 pE3 vE3).symm.trans (eq_of_packed g packedE3Row5)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedE3Row6 : equalCheck 4171849679533027504677776769862406473833407270227837441302815640277772901915313574263597826048 (wordRow (lin 3) uE3 pE3 vE3 6) (.atom [])=true := by decide

theorem actualE3Row6 (g : K) : rowValue (values g (lin 3)) (values g uE3) (values g pE3) (values g vE3) 6=0 :=
  (rowSpec6 g (lin 3) uE3 pE3 vE3).symm.trans (eq_of_packed g packedE3Row6)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedE3Row7 : equalCheck 4171849679533027504677776769862406473833407270227837441302815640277772901915313574263597826048 (wordRow (lin 3) uE3 pE3 vE3 7) (.atom [])=true := by decide

theorem actualE3Row7 (g : K) : rowValue (values g (lin 3)) (values g uE3) (values g pE3) (values g vE3) 7=0 :=
  (rowSpec7 g (lin 3) uE3 pE3 vE3).symm.trans (eq_of_packed g packedE3Row7)

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
