module

public import RKCert.ReviewedNative.SDIRK8MarkSecC4Data

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
variable {K : Type*} [Field K]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedC4Row0 : equalCheck 65185151242703554760590262029100101153646988597309960020356494379340201592426774597868716032 (wordRow (lin 4) uC4 pC4 vC4 0) (.atom rC4)=true := by decide

theorem actualC4Row0 (g : K) : rowValue (values g (lin 4)) (values g uC4) (values g pC4) (values g vC4) 0=IntegerPolyRootReplay.eval rC4 g :=
  (rowSpec0 g (lin 4) uC4 pC4 vC4).symm.trans (eq_of_packed g packedC4Row0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedC4Row1 : equalCheck 2085924839766513752338888384931203236916703635113918720651407820138886450957656787131798913024 (wordRow (lin 4) uC4 pC4 vC4 1) (.atom [])=true := by decide

theorem actualC4Row1 (g : K) : rowValue (values g (lin 4)) (values g uC4) (values g pC4) (values g vC4) 1=0 :=
  (rowSpec1 g (lin 4) uC4 pC4 vC4).symm.trans (eq_of_packed g packedC4Row1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedC4Row2 : equalCheck 33374797436264220037422214158899251790667258161822699530422525122222183215322508594108782608384 (wordRow (lin 4) uC4 pC4 vC4 2) (.atom [])=true := by decide

theorem actualC4Row2 (g : K) : rowValue (values g (lin 4)) (values g uC4) (values g pC4) (values g vC4) 2=0 :=
  (rowSpec2 g (lin 4) uC4 pC4 vC4).symm.trans (eq_of_packed g packedC4Row2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedC4Row3 : equalCheck 266998379490113760299377713271194014325338065294581596243380200977777465722580068752870260867072 (wordRow (lin 4) uC4 pC4 vC4 3) (.atom [])=true := by decide

theorem actualC4Row3 (g : K) : rowValue (values g (lin 4)) (values g uC4) (values g pC4) (values g vC4) 3=0 :=
  (rowSpec3 g (lin 4) uC4 pC4 vC4).symm.trans (eq_of_packed g packedC4Row3)

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
