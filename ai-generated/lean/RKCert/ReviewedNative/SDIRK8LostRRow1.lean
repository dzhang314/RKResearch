module

public import RKCert.ReviewedNative.SDIRK8LostRWitness

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing
variable {K : Type*} [CommRing K]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem rPacked4 : equalCheck (2^242) (wordRow L uR R vR 4) (.atom [])=true := by decide

theorem rRow4 (g : K) : rowValue (values g L) (values g uR) (values g R) (values g vR) 4=0 :=
  (rowSpec4 g L uR R vR).symm.trans (eq_of_packed g rPacked4)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem rPacked5 : equalCheck (2^244) (wordRow L uR R vR 5) (.atom [])=true := by decide

theorem rRow5 (g : K) : rowValue (values g L) (values g uR) (values g R) (values g vR) 5=0 :=
  (rowSpec5 g L uR R vR).symm.trans (eq_of_packed g rPacked5)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem rPacked6 : equalCheck (2^245) (wordRow L uR R vR 6) (.atom [])=true := by decide

theorem rRow6 (g : K) : rowValue (values g L) (values g uR) (values g R) (values g vR) 6=0 :=
  (rowSpec6 g L uR R vR).symm.trans (eq_of_packed g rPacked6)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem rPacked7 : equalCheck (2^246) (wordRow L uR R vR 7) (.atom [])=true := by decide

theorem rRow7 (g : K) : rowValue (values g L) (values g uR) (values g R) (values g vR) 7=0 :=
  (rowSpec7 g L uR R vR).symm.trans (eq_of_packed g rPacked7)

end RKResearch.Certified.Graded.DepthEight.LostHead
