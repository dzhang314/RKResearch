module

public import RKCert.ReviewedNative.SDIRK8LostRWitness

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing
variable {K : Type*} [CommRing K]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem rPacked8 : equalCheck (2^246) (wordRow L uR R vR 8) (.atom [])=true := by decide

theorem rRow8 (g : K) : rowValue (values g L) (values g uR) (values g R) (values g vR) 8=0 :=
  (rowSpec8 g L uR R vR).symm.trans (eq_of_packed g rPacked8)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem rPacked9 : equalCheck (2^246) (wordRow L uR R vR 9) (.atom [])=true := by decide

theorem rRow9 (g : K) : rowValue (values g L) (values g uR) (values g R) (values g vR) 9=0 :=
  (rowSpec9 g L uR R vR).symm.trans (eq_of_packed g rPacked9)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem rPackedA : equalCheck (2^244) (wordRow L uR R vR 10) (.atom [])=true := by decide

theorem rRowA (g : K) : rowValue (values g L) (values g uR) (values g R) (values g vR) 10=0 :=
  (rowSpecA g L uR R vR).symm.trans (eq_of_packed g rPackedA)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem rPackedB : equalCheck (2^242) (wordRow L uR R vR 11) (.atom [])=true := by decide

theorem rRowB (g : K) : rowValue (values g L) (values g uR) (values g R) (values g vR) 11=0 :=
  (rowSpecB g L uR R vR).symm.trans (eq_of_packed g rPackedB)

end RKResearch.Certified.Graded.DepthEight.LostHead
