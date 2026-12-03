module

public import RKCert.ReviewedNative.SDIRK8MarkSecE3Data

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
variable {K : Type*} [Field K]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedE3Row8 : equalCheck 4171849679533027504677776769862406473833407270227837441302815640277772901915313574263597826048 (wordRow (lin 3) uE3 pE3 vE3 8) (.atom [])=true := by decide

theorem actualE3Row8 (g : K) : rowValue (values g (lin 3)) (values g uE3) (values g pE3) (values g vE3) 8=0 :=
  (rowSpec8 g (lin 3) uE3 pE3 vE3).symm.trans (eq_of_packed g packedE3Row8)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedE3Row9 : equalCheck 4171849679533027504677776769862406473833407270227837441302815640277772901915313574263597826048 (wordRow (lin 3) uE3 pE3 vE3 9) (.atom [])=true := by decide

theorem actualE3Row9 (g : K) : rowValue (values g (lin 3)) (values g uE3) (values g pE3) (values g vE3) 9=0 :=
  (rowSpec9 g (lin 3) uE3 pE3 vE3).symm.trans (eq_of_packed g packedE3Row9)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedE3RowA : equalCheck 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512 (wordRow (lin 3) uE3 pE3 vE3 10) (.atom [])=true := by decide

theorem actualE3RowA (g : K) : rowValue (values g (lin 3)) (values g uE3) (values g pE3) (values g vE3) 10=0 :=
  (rowSpecA g (lin 3) uE3 pE3 vE3).symm.trans (eq_of_packed g packedE3RowA)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedE3RowB : equalCheck 260740604970814219042361048116400404614587954389239840081425977517360806369707098391474864128 (wordRow (lin 3) uE3 pE3 vE3 11) (.atom [])=true := by decide

theorem actualE3RowB (g : K) : rowValue (values g (lin 3)) (values g uE3) (values g pE3) (values g vE3) 11=0 :=
  (rowSpecB g (lin 3) uE3 pE3 vE3).symm.trans (eq_of_packed g packedE3RowB)

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
