module

public import RKCert.ReviewedNative.SDIRK8MarkedCellNNCWords
public import RKCert.ReviewedNative.SDIRK8MarkedCellNNCData
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedCell
open ShiftedWords Accelerated CubicReads
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 2400000 in
theorem cellNNC (g x y : K) : 40320*trace g (g*x) (g*y) [.hop g,.hop g,.mark 0]=g^6*value dataNNC g x y := by
  rw [scaled]
  change fourReads _ _ _ _ (40320*model [.hop g,.mark (g+g*x),.hop g,.hop g,.mark 0,.mark (1-g-g*y),.hop g] 1)
    (40320*model [.hop g,.hop g,.hop g,.hop g,.mark 0,.mark (1-g-g*y),.hop g] 1)
    (40320*model [.hop g,.mark (g+g*x),.hop g,.hop g,.mark 0,.hop g,.hop g] 1)
    (40320*model [.hop g,.hop g,.hop g,.hop g,.mark 0,.hop g,.hop g] 1)=_
  rw [rNNCMM,rNNCHM,rNNCMH,rNNCHH]
  simp only [fourReads,slope,feedCoefficient,vNNCMM,vNNCHM,vNNCMH,vNNCHH,value,panel,dataNNC,IntegerPolyRootReplay.eval]
  push_cast
  ring

end RKResearch.Certified.Graded.DepthEight.MarkedCell
