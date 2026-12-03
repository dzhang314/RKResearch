module

public import RKCert.ReviewedNative.SDIRK8MarkSecC3Data

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
variable {K : Type*} [Field K]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedC3Row4 : equalCheck 15914343565113172548972231940698266883214596825515126958094847260581103904401068017057792 (wordRow (lin 3) uC3 pC3 vC3 4) (.atom [])=true := by decide

theorem actualC3Row4 (g : K) : rowValue (values g (lin 3)) (values g uC3) (values g pC3) (values g vC3) 4=0 :=
  (rowSpec4 g (lin 3) uC3 pC3 vC3).symm.trans (eq_of_packed g packedC3Row4)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedC3Row5 : equalCheck 31828687130226345097944463881396533766429193651030253916189694521162207808802136034115584 (wordRow (lin 3) uC3 pC3 vC3 5) (.atom [])=true := by decide

theorem actualC3Row5 (g : K) : rowValue (values g (lin 3)) (values g uC3) (values g pC3) (values g vC3) 5=0 :=
  (rowSpec5 g (lin 3) uC3 pC3 vC3).symm.trans (eq_of_packed g packedC3Row5)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedC3Row6 : equalCheck 127314748520905380391777855525586135065716774604121015664758778084648831235208544136462336 (wordRow (lin 3) uC3 pC3 vC3 6) (.atom [])=true := by decide

theorem actualC3Row6 (g : K) : rowValue (values g (lin 3)) (values g uC3) (values g pC3) (values g vC3) 6=0 :=
  (rowSpec6 g (lin 3) uC3 pC3 vC3).symm.trans (eq_of_packed g packedC3Row6)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedC3Row7 : equalCheck 127314748520905380391777855525586135065716774604121015664758778084648831235208544136462336 (wordRow (lin 3) uC3 pC3 vC3 7) (.atom [])=true := by decide

theorem actualC3Row7 (g : K) : rowValue (values g (lin 3)) (values g uC3) (values g pC3) (values g vC3) 7=0 :=
  (rowSpec7 g (lin 3) uC3 pC3 vC3).symm.trans (eq_of_packed g packedC3Row7)

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
