module

public import RKCert.ReviewedNative.SDIRK8RegularWordCellCWords
public import RKCert.ReviewedNative.SDIRK8RegularWordCellCData
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedCell
open ShiftedWords Accelerated CubicReads
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 2400000 in
theorem cellC (g x y : K) : 40320*trace g (g*x) (g*y) [.mark 0]=g^6*value dataC g x y := by
  rw [scaled]
  change fourReads _ _ _ _ (40320*model [.hop g,.mark (g+g*x),.mark 0,.mark (1-g-g*y),.hop g] 1)
    (40320*model [.hop g,.hop g,.mark 0,.mark (1-g-g*y),.hop g] 1)
    (40320*model [.hop g,.mark (g+g*x),.mark 0,.hop g,.hop g] 1)
    (40320*model [.hop g,.hop g,.mark 0,.hop g,.hop g] 1)=_
  rw [rCMM,rCHM,rCMH,rCHH]
  simp only [fourReads,slope,feedCoefficient,vCMM,vCHM,vCMH,vCHH,value,panel,dataC,IntegerPolyRootReplay.eval]
  push_cast
  ring

end RKResearch.Certified.Graded.DepthEight.MarkedCell
