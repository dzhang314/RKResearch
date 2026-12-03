module

public import RKCert.ReviewedNative.SDIRK8ShortPencilWords10
public import RKCert.ReviewedNative.SDIRK8ShortPencilWords11
public import RKCert.ReviewedNative.SDIRK8ShortPencilWords12
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.OrientedPencil
open GradedPathHeight GradedPathHeight.CubicPencil ShiftedWords ShiftedWords.Mirror DepthEight.LostHead DepthEight.ShortFace
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {K : Type*} [Field K] [CharZero K]

theorem physical_grid1 (g y : K) (i j : Fin 3) :
    scaledEntry g y 2 i j=hor4 y (values g (pencilBank1 i j)) := by
  fin_cases i <;> fin_cases j
  · exact slot100 g y
  · exact slot101 g y
  · exact slot102 g y
  · exact slot110 g y
  · exact slot111 g y
  · exact slot112 g y
  · exact slot120 g y
  · exact slot121 g y
  · exact slot122 g y

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem read_det1 (g y : K) :
    Profile.pencil3 (scaledEntry g y 2)=hor4 y (values g pencilL1) := by
  simp only [Profile.pencil3,slot100,slot101,slot102,slot110,slot111,slot112,slot120,slot121,slot122,hor4,values,pencilBank1,pencilL1,IntegerPolyRootReplay.eval]
  push_cast
  ring

end RKResearch.Certified.Graded.OrientedPencil
