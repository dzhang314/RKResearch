module

public import RKCert.ReviewedNative.SDIRK8MarkSecE4Data

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
variable {K : Type*} [Field K]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedE4Row8 : equalCheck 1119872371088902105278721140284222139060822748617324767449994550481895935590080472690438746635803557888 (wordRow (lin 4) uE4 pE4 vE4 8) (.atom [])=true := by decide

theorem actualE4Row8 (g : K) : rowValue (values g (lin 4)) (values g uE4) (values g pE4) (values g vE4) 8=0 :=
  (rowSpec8 g (lin 4) uE4 pE4 vE4).symm.trans (eq_of_packed g packedE4Row8)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedE4Row9 : equalCheck 559936185544451052639360570142111069530411374308662383724997275240947967795040236345219373317901778944 (wordRow (lin 4) uE4 pE4 vE4 9) (.atom [])=true := by decide

theorem actualE4Row9 (g : K) : rowValue (values g (lin 4)) (values g uE4) (values g pE4) (values g vE4) 9=0 :=
  (rowSpec9 g (lin 4) uE4 pE4 vE4).symm.trans (eq_of_packed g packedE4Row9)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedE4RowA : equalCheck 279968092772225526319680285071055534765205687154331191862498637620473983897520118172609686658950889472 (wordRow (lin 4) uE4 pE4 vE4 10) (.atom [])=true := by decide

theorem actualE4RowA (g : K) : rowValue (values g (lin 4)) (values g uE4) (values g pE4) (values g vE4) 10=0 :=
  (rowSpecA g (lin 4) uE4 pE4 vE4).symm.trans (eq_of_packed g packedE4RowA)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedE4RowB : equalCheck 34996011596528190789960035633881941845650710894291398982812329702559247987190014771576210832368861184 (wordRow (lin 4) uE4 pE4 vE4 11) (.atom [])=true := by decide

theorem actualE4RowB (g : K) : rowValue (values g (lin 4)) (values g uE4) (values g pE4) (values g vE4) 11=0 :=
  (rowSpecB g (lin 4) uE4 pE4 vE4).symm.trans (eq_of_packed g packedE4RowB)

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
