module

public import RKCert.ReviewedNative.SDIRK8MarkedCellCCNWords
public import RKCert.ReviewedNative.SDIRK8MarkedCellCCNData
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedCell
open ShiftedWords Accelerated CubicReads
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 2400000 in
theorem cellCCN (g x y : K) : 40320*trace g (g*x) (g*y) [.mark 0,.mark 0,.hop g]=g^6*value dataCCN g x y := by
  rw [scaled]
  change fourReads _ _ _ _ (40320*model [.hop g,.mark (g+g*x),.mark 0,.mark 0,.hop g,.mark (1-g-g*y),.hop g] 1)
    (40320*model [.hop g,.hop g,.mark 0,.mark 0,.hop g,.mark (1-g-g*y),.hop g] 1)
    (40320*model [.hop g,.mark (g+g*x),.mark 0,.mark 0,.hop g,.hop g,.hop g] 1)
    (40320*model [.hop g,.hop g,.mark 0,.mark 0,.hop g,.hop g,.hop g] 1)=_
  rw [rCCNMM,rCCNHM,rCCNMH,rCCNHH]
  simp only [fourReads,slope,feedCoefficient,vCCNMM,vCCNHM,vCCNMH,vCCNHH,value,panel,dataCCN,IntegerPolyRootReplay.eval]
  push_cast
  ring

end RKResearch.Certified.Graded.DepthEight.MarkedCell
