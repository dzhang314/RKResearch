module

public import RKCert.ReviewedNative.SDIRK8NodalInput2
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.OrdinaryNodal
open ThreeClocks OrientedPencil DepthEight.LostHead DepthEight.ShortFace IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {K : Type*} [Field K]

set_option maxHeartbeats 2300000 in
theorem actual_moment20 (g y d : K) :
    gridMoment g d g (g*y) 0=quadratic (valQ g y q2_00) (valQ g y q2_01) (valQ g y q2_02) d := by
  simp [gridMoment,grid,ScaledNodalQuadrature.read,ScaledNodalQuadrature.weight,quadratic,
    valQ,hor3,values,q2_00,q2_01,q2_02,IntegerPolyRootReplay.eval]
  ring

end RKResearch.Certified.Graded.DepthNine.OrdinaryNodal
