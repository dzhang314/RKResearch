module

public import RKCert.ReviewedNative.SDIRK8NodalInput1
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.OrdinaryNodal
open ThreeClocks OrientedPencil DepthEight.LostHead DepthEight.ShortFace IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {K : Type*} [Field K]

set_option maxHeartbeats 2300000 in
theorem actual_moment11 (g y d : K) :
    gridMoment (2*g) d g (g*y) 1=quadratic (valQ g y q1_10) (valQ g y q1_11) (valQ g y q1_12) d := by
  simp [gridMoment,grid,ScaledNodalQuadrature.read,ScaledNodalQuadrature.weight,quadratic,
    valQ,hor3,values,q1_10,q1_11,q1_12,IntegerPolyRootReplay.eval]
  ring

end RKResearch.Certified.Graded.DepthNine.OrdinaryNodal
