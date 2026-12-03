module

public import RKCert.ReviewedNative.SDIRK8NodalInput2
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.OrdinaryNodal
open ThreeClocks OrientedPencil DepthEight.LostHead DepthEight.ShortFace IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {K : Type*} [Field K]

set_option maxHeartbeats 2300000 in
theorem actual_moment21 (g y d : K) :
    gridMoment g d g (g*y) 1=quadratic (valQ g y q2_10) (valQ g y q2_11) (valQ g y q2_12) d := by
  simp [gridMoment,grid,ScaledNodalQuadrature.read,ScaledNodalQuadrature.weight,quadratic,
    valQ,hor3,values,q2_10,q2_11,q2_12,IntegerPolyRootReplay.eval]
  ring

end RKResearch.Certified.Graded.DepthNine.OrdinaryNodal
