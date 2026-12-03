module

public import RKCert.ReviewedNative.SDIRK8NodalMinors2
public import RKCert.ReviewedNative.SDIRK8NodalMoment20
public import RKCert.ReviewedNative.SDIRK8NodalMoment21
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.OrdinaryNodal
open ThreeClocks OrientedPencil DepthEight.LostHead DepthEight.ShortFace IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {K : Type*} [Field K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3800000 in
theorem spacing_product2 (g y : K) :
    (valWide g y minor2_0)^2-(valWide g y minor2_1)*(valWide g y minor2_2)=112*valWide g y critical2 := by
  simp [valWide,hor10,values,minor2_0,minor2_1,minor2_2,critical2,IntegerPolyRootReplay.eval]
  ring

theorem spacing_critical2 [CharZero K] (g y d : K) (p : MomentPair g d g (g*y)) :
    valWide g y critical2=0 := by
  have z:=((actual_moment20 g y d).symm).trans p.zero
  have o:=((actual_moment21 g y d).symm).trans p.one
  have q:=vanished_spacing _ _ _ _ _ _ d z o
  unfold spacingRes at q
  rw [spacing_minor20,spacing_minor21,spacing_minor22,spacing_product2] at q
  exact (mul_eq_zero.mp q).resolve_left (by norm_num)

end RKResearch.Certified.Graded.DepthNine.OrdinaryNodal
