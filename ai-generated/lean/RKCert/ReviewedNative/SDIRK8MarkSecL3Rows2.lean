module

public import RKCert.ReviewedNative.SDIRK8MarkSecL3Data

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
variable {K : Type*} [Field K]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedL3Row8 : equalCheck 254629497041810760783555711051172270131433549208242031329517556169297662470417088272924672 (wordRow (lin 3) uL3 pL3 vL3 8) (.atom [])=true := by decide

theorem actualL3Row8 (g : K) : rowValue (values g (lin 3)) (values g uL3) (values g pL3) (values g vL3) 8=0 :=
  (rowSpec8 g (lin 3) uL3 pL3 vL3).symm.trans (eq_of_packed g packedL3Row8)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedL3Row9 : equalCheck 127314748520905380391777855525586135065716774604121015664758778084648831235208544136462336 (wordRow (lin 3) uL3 pL3 vL3 9) (.atom [])=true := by decide

theorem actualL3Row9 (g : K) : rowValue (values g (lin 3)) (values g uL3) (values g pL3) (values g vL3) 9=0 :=
  (rowSpec9 g (lin 3) uL3 pL3 vL3).symm.trans (eq_of_packed g packedL3Row9)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedL3RowA : equalCheck 63657374260452690195888927762793067532858387302060507832379389042324415617604272068231168 (wordRow (lin 3) uL3 pL3 vL3 10) (.atom [])=true := by decide

theorem actualL3RowA (g : K) : rowValue (values g (lin 3)) (values g uL3) (values g pL3) (values g vL3) 10=0 :=
  (rowSpecA g (lin 3) uL3 pL3 vL3).symm.trans (eq_of_packed g packedL3RowA)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedL3RowB : equalCheck 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 (wordRow (lin 3) uL3 pL3 vL3 11) (.atom [])=true := by decide

theorem actualL3RowB (g : K) : rowValue (values g (lin 3)) (values g uL3) (values g pL3) (values g vL3) 11=0 :=
  (rowSpecB g (lin 3) uL3 pL3 vL3).symm.trans (eq_of_packed g packedL3RowB)

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
