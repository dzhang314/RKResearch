module

public import RKCert.ReviewedNative.SDIRK8MarkSecL4Data

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
variable {K : Type*} [Field K]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedL4Row0 : equalCheck 32592575621351777380295131014550050576823494298654980010178247189670100796213387298934358016 (wordRow (lin 4) uL4 pL4 vL4 0) (.atom rL4)=true := by decide

theorem actualL4Row0 (g : K) : rowValue (values g (lin 4)) (values g uL4) (values g pL4) (values g vL4) 0=IntegerPolyRootReplay.eval rL4 g :=
  (rowSpec0 g (lin 4) uL4 pL4 vL4).symm.trans (eq_of_packed g packedL4Row0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedL4Row1 : equalCheck 2085924839766513752338888384931203236916703635113918720651407820138886450957656787131798913024 (wordRow (lin 4) uL4 pL4 vL4 1) (.atom [])=true := by decide

theorem actualL4Row1 (g : K) : rowValue (values g (lin 4)) (values g uL4) (values g pL4) (values g vL4) 1=0 :=
  (rowSpec1 g (lin 4) uL4 pL4 vL4).symm.trans (eq_of_packed g packedL4Row1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedL4Row2 : equalCheck 33374797436264220037422214158899251790667258161822699530422525122222183215322508594108782608384 (wordRow (lin 4) uL4 pL4 vL4 2) (.atom [])=true := by decide

theorem actualL4Row2 (g : K) : rowValue (values g (lin 4)) (values g uL4) (values g pL4) (values g vL4) 2=0 :=
  (rowSpec2 g (lin 4) uL4 pL4 vL4).symm.trans (eq_of_packed g packedL4Row2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedL4Row3 : equalCheck 266998379490113760299377713271194014325338065294581596243380200977777465722580068752870260867072 (wordRow (lin 4) uL4 pL4 vL4 3) (.atom [])=true := by decide

theorem actualL4Row3 (g : K) : rowValue (values g (lin 4)) (values g uL4) (values g pL4) (values g vL4) 3=0 :=
  (rowSpec3 g (lin 4) uL4 pL4 vL4).symm.trans (eq_of_packed g packedL4Row3)

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
