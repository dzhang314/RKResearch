module

public import RKCert.ReviewedNative.SDIRK8RegularWordCellEmptyWords
public import RKCert.ReviewedNative.SDIRK8RegularWordCellEmptyData
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedCell
open ShiftedWords Accelerated CubicReads
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 2400000 in
theorem cellEmpty (g x y : K) : 40320*trace g (g*x) (g*y) []=g^6*value dataEmpty g x y := by
  rw [scaled]
  change fourReads _ _ _ _ (40320*model [.hop g,.mark (g+g*x),.mark (1-g-g*y),.hop g] 1)
    (40320*model [.hop g,.hop g,.mark (1-g-g*y),.hop g] 1)
    (40320*model [.hop g,.mark (g+g*x),.hop g,.hop g] 1)
    (40320*model [.hop g,.hop g,.hop g,.hop g] 1)=_
  rw [rEmptyMM,rEmptyHM,rEmptyMH,rEmptyHH]
  simp only [fourReads,slope,feedCoefficient,vEmptyMM,vEmptyHM,vEmptyMH,vEmptyHH,value,panel,dataEmpty,IntegerPolyRootReplay.eval]
  push_cast
  ring

end RKResearch.Certified.Graded.DepthEight.MarkedCell
