module

public import RKCert.ReviewedNative.SDIRK8MarkSecL4Data

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
variable {K : Type*} [Field K]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedL4Row8 : equalCheck 34175792574734561318320347298712833833643272357706444319152665725155515612490248800367393390985216 (wordRow (lin 4) uL4 pL4 vL4 8) (.atom [])=true := by decide

theorem actualL4Row8 (g : K) : rowValue (values g (lin 4)) (values g uL4) (values g pL4) (values g vL4) 8=0 :=
  (rowSpec8 g (lin 4) uL4 pL4 vL4).symm.trans (eq_of_packed g packedL4Row8)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedL4Row9 : equalCheck 17087896287367280659160173649356416916821636178853222159576332862577757806245124400183696695492608 (wordRow (lin 4) uL4 pL4 vL4 9) (.atom [])=true := by decide

theorem actualL4Row9 (g : K) : rowValue (values g (lin 4)) (values g uL4) (values g pL4) (values g vL4) 9=0 :=
  (rowSpec9 g (lin 4) uL4 pL4 vL4).symm.trans (eq_of_packed g packedL4Row9)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedL4RowA : equalCheck 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746304 (wordRow (lin 4) uL4 pL4 vL4 10) (.atom [])=true := by decide

theorem actualL4RowA (g : K) : rowValue (values g (lin 4)) (values g uL4) (values g pL4) (values g vL4) 10=0 :=
  (rowSpecA g (lin 4) uL4 pL4 vL4).symm.trans (eq_of_packed g packedL4RowA)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedL4RowB : equalCheck 1067993517960455041197510853084776057301352261178326384973520803911109862890320275011481043468288 (wordRow (lin 4) uL4 pL4 vL4 11) (.atom [])=true := by decide

theorem actualL4RowB (g : K) : rowValue (values g (lin 4)) (values g uL4) (values g pL4) (values g vL4) 11=0 :=
  (rowSpecB g (lin 4) uL4 pL4 vL4).symm.trans (eq_of_packed g packedL4RowB)

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
