module

public import RKCert.ReviewedNative.SDIRK8CentralSecantFoundation
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.CentralSecant
open ThreeCoordinateKernel AffineCubicSecants CentralPower IntegerPolyRootReplay IntegerPolyRootReplay.Packing LostHead
def f2 : ℕ→ZP
  | 0 => [32,-448,1344]
  | 1 => [72,-1008,3024]
  | 2 => [48,-1568,17808,-87360,188160,-161280,40320]
  | 3 => [8,-336,5040,-33600,100800,-120960,40320]
  | 4 => [-80,1344,-6048,6720]
  | 5 => [-112,2744,-21840,68880,-87360,40320]
  | 6 => [-32,1176,-15120,84000,-201600,181440,-40320]
  | 7 => [64,-1456,10080,-23520,13440]
  | 8 => [40,-1232,12768,-53760,87360,-40320]
  | 9 => [-16,448,-4032,13440,-13440]
  | _ => []

variable {K : Type*} [Field K]

theorem model2 (g s p : K) : cubicForm (values g f2) s p=phi2 g s p := by
  simp only [cubicForm,values,f2,IntegerPolyRootReplay.eval,phi2]
  push_cast
  ring

end RKResearch.Certified.Graded.DepthEight.CentralSecant
