module

public import RKCert.ReviewedNative.SDIRK8MarkSecL4Data

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
variable {K : Type*} [Field K]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedL4Row4 : equalCheck 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936576 (wordRow (lin 4) uL4 pL4 vL4 4) (.atom [])=true := by decide

theorem actualL4Row4 (g : K) : rowValue (values g (lin 4)) (values g uL4) (values g pL4) (values g vL4) 4=0 :=
  (rowSpec4 g (lin 4) uL4 pL4 vL4).symm.trans (eq_of_packed g packedL4Row4)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedL4Row5 : equalCheck 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746304 (wordRow (lin 4) uL4 pL4 vL4 5) (.atom [])=true := by decide

theorem actualL4Row5 (g : K) : rowValue (values g (lin 4)) (values g uL4) (values g pL4) (values g vL4) 5=0 :=
  (rowSpec5 g (lin 4) uL4 pL4 vL4).symm.trans (eq_of_packed g packedL4Row5)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedL4Row6 : equalCheck 17087896287367280659160173649356416916821636178853222159576332862577757806245124400183696695492608 (wordRow (lin 4) uL4 pL4 vL4 6) (.atom [])=true := by decide

theorem actualL4Row6 (g : K) : rowValue (values g (lin 4)) (values g uL4) (values g pL4) (values g vL4) 6=0 :=
  (rowSpec6 g (lin 4) uL4 pL4 vL4).symm.trans (eq_of_packed g packedL4Row6)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedL4Row7 : equalCheck 34175792574734561318320347298712833833643272357706444319152665725155515612490248800367393390985216 (wordRow (lin 4) uL4 pL4 vL4 7) (.atom [])=true := by decide

theorem actualL4Row7 (g : K) : rowValue (values g (lin 4)) (values g uL4) (values g pL4) (values g vL4) 7=0 :=
  (rowSpec7 g (lin 4) uL4 pL4 vL4).symm.trans (eq_of_packed g packedL4Row7)

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
