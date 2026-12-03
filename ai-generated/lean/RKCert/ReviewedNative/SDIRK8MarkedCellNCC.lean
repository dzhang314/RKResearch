module

public import RKCert.ReviewedNative.SDIRK8MarkedCellNCCWords
public import RKCert.ReviewedNative.SDIRK8MarkedCellNCCData
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedCell
open ShiftedWords Accelerated CubicReads
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 2400000 in
theorem cellNCC (g x y : K) : 40320*trace g (g*x) (g*y) [.hop g,.mark 0,.mark 0]=g^6*value dataNCC g x y := by
  rw [scaled]
  change fourReads _ _ _ _ (40320*model [.hop g,.mark (g+g*x),.hop g,.mark 0,.mark 0,.mark (1-g-g*y),.hop g] 1)
    (40320*model [.hop g,.hop g,.hop g,.mark 0,.mark 0,.mark (1-g-g*y),.hop g] 1)
    (40320*model [.hop g,.mark (g+g*x),.hop g,.mark 0,.mark 0,.hop g,.hop g] 1)
    (40320*model [.hop g,.hop g,.hop g,.mark 0,.mark 0,.hop g,.hop g] 1)=_
  rw [rNCCMM,rNCCHM,rNCCMH,rNCCHH]
  simp only [fourReads,slope,feedCoefficient,vNCCMM,vNCCHM,vNCCMH,vNCCHH,value,panel,dataNCC,IntegerPolyRootReplay.eval]
  push_cast
  ring

end RKResearch.Certified.Graded.DepthEight.MarkedCell
