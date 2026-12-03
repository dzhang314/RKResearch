module

public import RKCert.ReviewedNative.SDIRK8NodalInput1
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.OrdinaryNodal
open ThreeClocks OrientedPencil DepthEight.LostHead DepthEight.ShortFace IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {K : Type*} [Field K]

set_option maxHeartbeats 2300000 in
theorem actual_moment10 (g y d : K) :
    gridMoment (2*g) d g (g*y) 0=quadratic (valQ g y q1_00) (valQ g y q1_01) (valQ g y q1_02) d := by
  simp [gridMoment,grid,ScaledNodalQuadrature.read,ScaledNodalQuadrature.weight,quadratic,
    valQ,hor3,values,q1_00,q1_01,q1_02,IntegerPolyRootReplay.eval]
  ring

end RKResearch.Certified.Graded.DepthNine.OrdinaryNodal
