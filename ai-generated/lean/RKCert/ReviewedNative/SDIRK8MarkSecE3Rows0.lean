module

public import RKCert.ReviewedNative.SDIRK8MarkSecE3Data

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
variable {K : Type*} [Field K]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedE3Row0 : equalCheck 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896 (wordRow (lin 3) uE3 pE3 vE3 0) (.atom rE3)=true := by decide

theorem actualE3Row0 (g : K) : rowValue (values g (lin 3)) (values g uE3) (values g pE3) (values g vE3) 0=IntegerPolyRootReplay.eval rE3 g :=
  (rowSpec0 g (lin 3) uE3 pE3 vE3).symm.trans (eq_of_packed g packedE3Row0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedE3Row1 : equalCheck 509258994083621521567111422102344540262867098416484062659035112338595324940834176545849344 (wordRow (lin 3) uE3 pE3 vE3 1) (.atom [])=true := by decide

theorem actualE3Row1 (g : K) : rowValue (values g (lin 3)) (values g uE3) (values g pE3) (values g vE3) 1=0 :=
  (rowSpec1 g (lin 3) uE3 pE3 vE3).symm.trans (eq_of_packed g packedE3Row1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedE3Row2 : equalCheck 8148143905337944345073782753637512644205873574663745002544561797417525199053346824733589504 (wordRow (lin 3) uE3 pE3 vE3 2) (.atom [])=true := by decide

theorem actualE3Row2 (g : K) : rowValue (values g (lin 3)) (values g uE3) (values g pE3) (values g vE3) 2=0 :=
  (rowSpec2 g (lin 3) uE3 pE3 vE3).symm.trans (eq_of_packed g packedE3Row2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedE3Row3 : equalCheck 65185151242703554760590262029100101153646988597309960020356494379340201592426774597868716032 (wordRow (lin 3) uE3 pE3 vE3 3) (.atom [])=true := by decide

theorem actualE3Row3 (g : K) : rowValue (values g (lin 3)) (values g uE3) (values g pE3) (values g vE3) 3=0 :=
  (rowSpec3 g (lin 3) uE3 pE3 vE3).symm.trans (eq_of_packed g packedE3Row3)

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
