module

public import RKCert.ReviewedNative.SDIRK8LostSWitness

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing
variable {K : Type*} [CommRing K]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem sPacked0 : equalCheck (2^211) (wordRow L uS S vS 0) (.atom resS)=true := by decide

theorem sRow0 (g : K) : rowValue (values g L) (values g uS) (values g S) (values g vS) 0=eval resS g :=
  (rowSpec0 g L uS S vS).symm.trans (eq_of_packed g sPacked0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem sPacked1 : equalCheck (2^216) (wordRow L uS S vS 1) (.atom [])=true := by decide

theorem sRow1 (g : K) : rowValue (values g L) (values g uS) (values g S) (values g vS) 1=0 :=
  (rowSpec1 g L uS S vS).symm.trans (eq_of_packed g sPacked1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem sPacked2 : equalCheck (2^220) (wordRow L uS S vS 2) (.atom [])=true := by decide

theorem sRow2 (g : K) : rowValue (values g L) (values g uS) (values g S) (values g vS) 2=0 :=
  (rowSpec2 g L uS S vS).symm.trans (eq_of_packed g sPacked2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem sPacked3 : equalCheck (2^223) (wordRow L uS S vS 3) (.atom [])=true := by decide

theorem sRow3 (g : K) : rowValue (values g L) (values g uS) (values g S) (values g vS) 3=0 :=
  (rowSpec3 g L uS S vS).symm.trans (eq_of_packed g sPacked3)

end RKResearch.Certified.Graded.DepthEight.LostHead
