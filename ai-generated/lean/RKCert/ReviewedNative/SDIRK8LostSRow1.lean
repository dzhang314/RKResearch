module

public import RKCert.ReviewedNative.SDIRK8LostSWitness

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing
variable {K : Type*} [CommRing K]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem sPacked4 : equalCheck (2^225) (wordRow L uS S vS 4) (.atom [])=true := by decide

theorem sRow4 (g : K) : rowValue (values g L) (values g uS) (values g S) (values g vS) 4=0 :=
  (rowSpec4 g L uS S vS).symm.trans (eq_of_packed g sPacked4)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem sPacked5 : equalCheck (2^227) (wordRow L uS S vS 5) (.atom [])=true := by decide

theorem sRow5 (g : K) : rowValue (values g L) (values g uS) (values g S) (values g vS) 5=0 :=
  (rowSpec5 g L uS S vS).symm.trans (eq_of_packed g sPacked5)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem sPacked6 : equalCheck (2^228) (wordRow L uS S vS 6) (.atom [])=true := by decide

theorem sRow6 (g : K) : rowValue (values g L) (values g uS) (values g S) (values g vS) 6=0 :=
  (rowSpec6 g L uS S vS).symm.trans (eq_of_packed g sPacked6)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem sPacked7 : equalCheck (2^229) (wordRow L uS S vS 7) (.atom [])=true := by decide

theorem sRow7 (g : K) : rowValue (values g L) (values g uS) (values g S) (values g vS) 7=0 :=
  (rowSpec7 g L uS S vS).symm.trans (eq_of_packed g sPacked7)

end RKResearch.Certified.Graded.DepthEight.LostHead
