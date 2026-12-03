module

public import RKCert.ReviewedNative.SDIRK8LostRWitness

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing
variable {K : Type*} [CommRing K]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem rPacked0 : equalCheck (2^226) (wordRow L uR R vR 0) (.atom resR)=true := by decide

theorem rRow0 (g : K) : rowValue (values g L) (values g uR) (values g R) (values g vR) 0=eval resR g :=
  (rowSpec0 g L uR R vR).symm.trans (eq_of_packed g rPacked0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem rPacked1 : equalCheck (2^232) (wordRow L uR R vR 1) (.atom [])=true := by decide

theorem rRow1 (g : K) : rowValue (values g L) (values g uR) (values g R) (values g vR) 1=0 :=
  (rowSpec1 g L uR R vR).symm.trans (eq_of_packed g rPacked1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem rPacked2 : equalCheck (2^236) (wordRow L uR R vR 2) (.atom [])=true := by decide

theorem rRow2 (g : K) : rowValue (values g L) (values g uR) (values g R) (values g vR) 2=0 :=
  (rowSpec2 g L uR R vR).symm.trans (eq_of_packed g rPacked2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem rPacked3 : equalCheck (2^239) (wordRow L uR R vR 3) (.atom [])=true := by decide

theorem rRow3 (g : K) : rowValue (values g L) (values g uR) (values g R) (values g vR) 3=0 :=
  (rowSpec3 g L uR R vR).symm.trans (eq_of_packed g rPacked3)

end RKResearch.Certified.Graded.DepthEight.LostHead
