module

public import RKCert.ReviewedNative.SDIRK8MarkSecC3Data

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
variable {K : Type*} [Field K]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedC3Row8 : equalCheck 254629497041810760783555711051172270131433549208242031329517556169297662470417088272924672 (wordRow (lin 3) uC3 pC3 vC3 8) (.atom [])=true := by decide

theorem actualC3Row8 (g : K) : rowValue (values g (lin 3)) (values g uC3) (values g pC3) (values g vC3) 8=0 :=
  (rowSpec8 g (lin 3) uC3 pC3 vC3).symm.trans (eq_of_packed g packedC3Row8)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedC3Row9 : equalCheck 127314748520905380391777855525586135065716774604121015664758778084648831235208544136462336 (wordRow (lin 3) uC3 pC3 vC3 9) (.atom [])=true := by decide

theorem actualC3Row9 (g : K) : rowValue (values g (lin 3)) (values g uC3) (values g pC3) (values g vC3) 9=0 :=
  (rowSpec9 g (lin 3) uC3 pC3 vC3).symm.trans (eq_of_packed g packedC3Row9)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedC3RowA : equalCheck 31828687130226345097944463881396533766429193651030253916189694521162207808802136034115584 (wordRow (lin 3) uC3 pC3 vC3 10) (.atom [])=true := by decide

theorem actualC3RowA (g : K) : rowValue (values g (lin 3)) (values g uC3) (values g pC3) (values g vC3) 10=0 :=
  (rowSpecA g (lin 3) uC3 pC3 vC3).symm.trans (eq_of_packed g packedC3RowA)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedC3RowB : equalCheck 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 (wordRow (lin 3) uC3 pC3 vC3 11) (.atom [])=true := by decide

theorem actualC3RowB (g : K) : rowValue (values g (lin 3)) (values g uC3) (values g pC3) (values g vC3) 11=0 :=
  (rowSpecB g (lin 3) uC3 pC3 vC3).symm.trans (eq_of_packed g packedC3RowB)

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
