module

public import RKCert.ReviewedNative.SDIRK8MarkSecE4Data

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
variable {K : Type*} [Field K]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedE4Row4 : equalCheck 69992023193056381579920071267763883691301421788582797965624659405118495974380029543152421664737722368 (wordRow (lin 4) uE4 pE4 vE4 4) (.atom [])=true := by decide

theorem actualE4Row4 (g : K) : rowValue (values g (lin 4)) (values g uE4) (values g pE4) (values g vE4) 4=0 :=
  (rowSpec4 g (lin 4) uE4 pE4 vE4).symm.trans (eq_of_packed g packedE4Row4)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedE4Row5 : equalCheck 279968092772225526319680285071055534765205687154331191862498637620473983897520118172609686658950889472 (wordRow (lin 4) uE4 pE4 vE4 5) (.atom [])=true := by decide

theorem actualE4Row5 (g : K) : rowValue (values g (lin 4)) (values g uE4) (values g pE4) (values g vE4) 5=0 :=
  (rowSpec5 g (lin 4) uE4 pE4 vE4).symm.trans (eq_of_packed g packedE4Row5)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedE4Row6 : equalCheck 559936185544451052639360570142111069530411374308662383724997275240947967795040236345219373317901778944 (wordRow (lin 4) uE4 pE4 vE4 6) (.atom [])=true := by decide

theorem actualE4Row6 (g : K) : rowValue (values g (lin 4)) (values g uE4) (values g pE4) (values g vE4) 6=0 :=
  (rowSpec6 g (lin 4) uE4 pE4 vE4).symm.trans (eq_of_packed g packedE4Row6)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedE4Row7 : equalCheck 1119872371088902105278721140284222139060822748617324767449994550481895935590080472690438746635803557888 (wordRow (lin 4) uE4 pE4 vE4 7) (.atom [])=true := by decide

theorem actualE4Row7 (g : K) : rowValue (values g (lin 4)) (values g uE4) (values g pE4) (values g vE4) 7=0 :=
  (rowSpec7 g (lin 4) uE4 pE4 vE4).symm.trans (eq_of_packed g packedE4Row7)

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
