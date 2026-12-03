module

public import RKCert.ReviewedNative.SDIRK8MarkedCellCNCWords
public import RKCert.ReviewedNative.SDIRK8MarkedCellCNCData
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedCell
open ShiftedWords Accelerated CubicReads
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 2400000 in
theorem cellCNC (g x y : K) : 40320*trace g (g*x) (g*y) [.mark 0,.hop g,.mark 0]=g^6*value dataCNC g x y := by
  rw [scaled]
  change fourReads _ _ _ _ (40320*model [.hop g,.mark (g+g*x),.mark 0,.hop g,.mark 0,.mark (1-g-g*y),.hop g] 1)
    (40320*model [.hop g,.hop g,.mark 0,.hop g,.mark 0,.mark (1-g-g*y),.hop g] 1)
    (40320*model [.hop g,.mark (g+g*x),.mark 0,.hop g,.mark 0,.hop g,.hop g] 1)
    (40320*model [.hop g,.hop g,.mark 0,.hop g,.mark 0,.hop g,.hop g] 1)=_
  rw [rCNCMM,rCNCHM,rCNCMH,rCNCHH]
  simp only [fourReads,slope,feedCoefficient,vCNCMM,vCNCHM,vCNCMH,vCNCHH,value,panel,dataCNC,IntegerPolyRootReplay.eval]
  push_cast
  ring

end RKResearch.Certified.Graded.DepthEight.MarkedCell
