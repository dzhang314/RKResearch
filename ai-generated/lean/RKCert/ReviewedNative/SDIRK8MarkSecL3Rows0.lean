module

public import RKCert.ReviewedNative.SDIRK8MarkSecL3Data

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
variable {K : Type*} [Field K]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedL3Row0 : equalCheck 485667223056432267729865476705879726660601709763034880312953102434726071301302124544 (wordRow (lin 3) uL3 pL3 vL3 0) (.atom rL3)=true := by decide

theorem actualL3Row0 (g : K) : rowValue (values g (lin 3)) (values g uL3) (values g pL3) (values g vL3) 0=IntegerPolyRootReplay.eval rL3 g :=
  (rowSpec0 g (lin 3) uL3 pL3 vL3).symm.trans (eq_of_packed g packedL3Row0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedL3Row1 : equalCheck 15541351137805832567355695254588151253139254712417116170014499277911234281641667985408 (wordRow (lin 3) uL3 pL3 vL3 1) (.atom [])=true := by decide

theorem actualL3Row1 (g : K) : rowValue (values g (lin 3)) (values g uL3) (values g pL3) (values g vL3) 1=0 :=
  (rowSpec1 g (lin 3) uL3 pL3 vL3).symm.trans (eq_of_packed g packedL3Row1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedL3Row2 : equalCheck 248661618204893321077691124073410420050228075398673858720231988446579748506266687766528 (wordRow (lin 3) uL3 pL3 vL3 2) (.atom [])=true := by decide

theorem actualL3Row2 (g : K) : rowValue (values g (lin 3)) (values g uL3) (values g pL3) (values g vL3) 2=0 :=
  (rowSpec2 g (lin 3) uL3 pL3 vL3).symm.trans (eq_of_packed g packedL3Row2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packedL3Row3 : equalCheck 1989292945639146568621528992587283360401824603189390869761855907572637988050133502132224 (wordRow (lin 3) uL3 pL3 vL3 3) (.atom [])=true := by decide

theorem actualL3Row3 (g : K) : rowValue (values g (lin 3)) (values g uL3) (values g pL3) (values g vL3) 3=0 :=
  (rowSpec3 g (lin 3) uL3 pL3 vL3).symm.trans (eq_of_packed g packedL3Row3)

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
