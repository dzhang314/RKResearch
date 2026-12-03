module

public import RKCert.ReviewedNative.SDIRK8NodalMinors1
public import RKCert.ReviewedNative.SDIRK8NodalMoment10
public import RKCert.ReviewedNative.SDIRK8NodalMoment11
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.OrdinaryNodal
open ThreeClocks OrientedPencil DepthEight.LostHead DepthEight.ShortFace IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {K : Type*} [Field K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3800000 in
theorem spacing_product1 (g y : K) :
    (valWide g y minor1_0)^2-(valWide g y minor1_1)*(valWide g y minor1_2)=112*valWide g y critical1 := by
  simp [valWide,hor10,values,minor1_0,minor1_1,minor1_2,critical1,IntegerPolyRootReplay.eval]
  ring

theorem spacing_critical1 [CharZero K] (g y d : K) (p : MomentPair (2*g) d g (g*y)) :
    valWide g y critical1=0 := by
  have z:=((actual_moment10 g y d).symm).trans p.zero
  have o:=((actual_moment11 g y d).symm).trans p.one
  have q:=vanished_spacing _ _ _ _ _ _ d z o
  unfold spacingRes at q
  rw [spacing_minor10,spacing_minor11,spacing_minor12,spacing_product1] at q
  exact (mul_eq_zero.mp q).resolve_left (by norm_num)

end RKResearch.Certified.Graded.DepthNine.OrdinaryNodal
