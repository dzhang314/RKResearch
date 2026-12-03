module

public import RKCert.ReviewedNative.SDIRK8MarkedCellNWords
public import RKCert.ReviewedNative.SDIRK8MarkedCellNData
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedCell
open ShiftedWords Accelerated CubicReads
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 2400000 in
theorem cellN (g x y : K) : 40320*trace g (g*x) (g*y) [.hop g]=g^6*value dataN g x y := by
  rw [scaled]
  change fourReads _ _ _ _ (40320*model [.hop g,.mark (g+g*x),.hop g,.mark (1-g-g*y),.hop g] 1)
    (40320*model [.hop g,.hop g,.hop g,.mark (1-g-g*y),.hop g] 1)
    (40320*model [.hop g,.mark (g+g*x),.hop g,.hop g,.hop g] 1)
    (40320*model [.hop g,.hop g,.hop g,.hop g,.hop g] 1)=_
  rw [rNMM,rNHM,rNMH,rNHH]
  simp only [fourReads,slope,feedCoefficient,vNMM,vNHM,vNMH,vNHH,value,panel,dataN,IntegerPolyRootReplay.eval]
  push_cast
  ring

end RKResearch.Certified.Graded.DepthEight.MarkedCell
