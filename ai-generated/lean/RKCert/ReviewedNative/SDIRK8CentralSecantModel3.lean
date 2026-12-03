module

public import RKCert.ReviewedNative.SDIRK8CentralSecantFoundation
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.CentralSecant
open ThreeCoordinateKernel AffineCubicSecants CentralPower IntegerPolyRootReplay IntegerPolyRootReplay.Packing LostHead
def f3 : ℕ→ZP
  | 0 => [4,-96,672,-1344]
  | 1 => [9,-216,1512,-3024]
  | 2 => [6,-272,4536,-35280,134400,-241920,181440,-40320]
  | 3 => [1,-56,1176,-11760,58800,-141120,141120,-40320]
  | 4 => [-10,272,-2352,7392,-6720]
  | 5 => [-14,504,-6384,35616,-90720,100800,-40320]
  | 6 => [-4,200,-3696,31920,-134400,262080,-201600,40320]
  | 7 => [8,-272,3136,-14784,26880,-13440]
  | 8 => [5,-216,3360,-23520,75600,-100800,40320]
  | 9 => [-2,80,-1120,6720,-16800,13440]
  | _ => []

variable {K : Type*} [Field K]

theorem model3 (g s p : K) : cubicForm (values g f3) s p=phi3 g s p := by
  simp only [cubicForm,values,f3,IntegerPolyRootReplay.eval,phi3]
  push_cast
  ring

end RKResearch.Certified.Graded.DepthEight.CentralSecant
