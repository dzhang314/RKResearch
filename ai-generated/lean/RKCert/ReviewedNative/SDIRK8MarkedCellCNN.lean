module

public import RKCert.ReviewedNative.SDIRK8MarkedCellCNNWords
public import RKCert.ReviewedNative.SDIRK8MarkedCellCNNData
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedCell
open ShiftedWords Accelerated CubicReads
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 2400000 in
theorem cellCNN (g x y : K) : 40320*trace g (g*x) (g*y) [.mark 0,.hop g,.hop g]=g^6*value dataCNN g x y := by
  rw [scaled]
  change fourReads _ _ _ _ (40320*model [.hop g,.mark (g+g*x),.mark 0,.hop g,.hop g,.mark (1-g-g*y),.hop g] 1)
    (40320*model [.hop g,.hop g,.mark 0,.hop g,.hop g,.mark (1-g-g*y),.hop g] 1)
    (40320*model [.hop g,.mark (g+g*x),.mark 0,.hop g,.hop g,.hop g,.hop g] 1)
    (40320*model [.hop g,.hop g,.mark 0,.hop g,.hop g,.hop g,.hop g] 1)=_
  rw [rCNNMM,rCNNHM,rCNNMH,rCNNHH]
  simp only [fourReads,slope,feedCoefficient,vCNNMM,vCNNHM,vCNNMH,vCNNHH,value,panel,dataCNN,IntegerPolyRootReplay.eval]
  push_cast
  ring

end RKResearch.Certified.Graded.DepthEight.MarkedCell
