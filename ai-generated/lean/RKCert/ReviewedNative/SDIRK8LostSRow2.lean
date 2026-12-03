module

public import RKCert.ReviewedNative.SDIRK8LostSWitness

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing
variable {K : Type*} [CommRing K]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem sPacked8 : equalCheck (2^229) (wordRow L uS S vS 8) (.atom [])=true := by decide

theorem sRow8 (g : K) : rowValue (values g L) (values g uS) (values g S) (values g vS) 8=0 :=
  (rowSpec8 g L uS S vS).symm.trans (eq_of_packed g sPacked8)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem sPacked9 : equalCheck (2^229) (wordRow L uS S vS 9) (.atom [])=true := by decide

theorem sRow9 (g : K) : rowValue (values g L) (values g uS) (values g S) (values g vS) 9=0 :=
  (rowSpec9 g L uS S vS).symm.trans (eq_of_packed g sPacked9)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem sPackedA : equalCheck (2^228) (wordRow L uS S vS 10) (.atom [])=true := by decide

theorem sRowA (g : K) : rowValue (values g L) (values g uS) (values g S) (values g vS) 10=0 :=
  (rowSpecA g L uS S vS).symm.trans (eq_of_packed g sPackedA)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem sPackedB : equalCheck (2^225) (wordRow L uS S vS 11) (.atom [])=true := by decide

theorem sRowB (g : K) : rowValue (values g L) (values g uS) (values g S) (values g vS) 11=0 :=
  (rowSpecB g L uS S vS).symm.trans (eq_of_packed g sPackedB)

end RKResearch.Certified.Graded.DepthEight.LostHead
