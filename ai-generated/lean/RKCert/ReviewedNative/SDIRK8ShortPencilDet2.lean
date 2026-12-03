module

public import RKCert.ReviewedNative.SDIRK8ShortPencilWords20
public import RKCert.ReviewedNative.SDIRK8ShortPencilWords21
public import RKCert.ReviewedNative.SDIRK8ShortPencilWords22
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.OrientedPencil
open GradedPathHeight GradedPathHeight.CubicPencil ShiftedWords ShiftedWords.Mirror DepthEight.LostHead DepthEight.ShortFace
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {K : Type*} [Field K] [CharZero K]

theorem physical_grid2 (g y : K) (i j : Fin 3) :
    scaledEntry g y 1 i j=hor4 y (values g (pencilBank2 i j)) := by
  fin_cases i <;> fin_cases j
  · exact slot200 g y
  · exact slot201 g y
  · exact slot202 g y
  · exact slot210 g y
  · exact slot211 g y
  · exact slot212 g y
  · exact slot220 g y
  · exact slot221 g y
  · exact slot222 g y

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem read_det2 (g y : K) :
    Profile.pencil3 (scaledEntry g y 1)=hor4 y (values g pencilL2) := by
  simp only [Profile.pencil3,slot200,slot201,slot202,slot210,slot211,slot212,slot220,slot221,slot222,hor4,values,pencilBank2,pencilL2,IntegerPolyRootReplay.eval]
  push_cast
  ring

end RKResearch.Certified.Graded.OrientedPencil
