module

public import RKCert.ReviewedNative.SDIRK8MarkSecE4Data

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
variable {K : Type*} [Field K]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedE4Row0 : equalCheck 1067993517960455041197510853084776057301352261178326384973520803911109862890320275011481043468288 (wordRow (lin 4) uE4 pE4 vE4 0) (.atom rE4)=true := by decide

theorem actualE4Row0 (g : K) : rowValue (values g (lin 4)) (values g uE4) (values g pE4) (values g vE4) 0=IntegerPolyRootReplay.eval rE4 g :=
  (rowSpec0 g (lin 4) uE4 pE4 vE4).symm.trans (eq_of_packed g packedE4Row0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedE4Row1 : equalCheck 68351585149469122636640694597425667667286544715412888638305331450311031224980497600734786781970432 (wordRow (lin 4) uE4 pE4 vE4 1) (.atom [])=true := by decide

theorem actualE4Row1 (g : K) : rowValue (values g (lin 4)) (values g uE4) (values g pE4) (values g vE4) 1=0 :=
  (rowSpec1 g (lin 4) uE4 pE4 vE4).symm.trans (eq_of_packed g packedE4Row1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedE4Row2 : equalCheck 1093625362391505962186251113558810682676584715446606218212885303204976499599687961611756588511526912 (wordRow (lin 4) uE4 pE4 vE4 2) (.atom [])=true := by decide

theorem actualE4Row2 (g : K) : rowValue (values g (lin 4)) (values g uE4) (values g pE4) (values g vE4) 2=0 :=
  (rowSpec2 g (lin 4) uE4 pE4 vE4).symm.trans (eq_of_packed g packedE4Row2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedE4Row3 : equalCheck 8749002899132047697490008908470485461412677723572849745703082425639811996797503692894052708092215296 (wordRow (lin 4) uE4 pE4 vE4 3) (.atom [])=true := by decide

theorem actualE4Row3 (g : K) : rowValue (values g (lin 4)) (values g uE4) (values g pE4) (values g vE4) 3=0 :=
  (rowSpec3 g (lin 4) uE4 pE4 vE4).symm.trans (eq_of_packed g packedE4Row3)

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
