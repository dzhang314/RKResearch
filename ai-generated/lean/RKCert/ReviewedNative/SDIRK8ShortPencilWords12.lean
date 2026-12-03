module

public import RKCert.ReviewedNative.SDIRK8ShortPencilData1
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.OrientedPencil
open GradedPathHeight GradedPathHeight.CubicPencil ShiftedWords ShiftedWords.Mirror DepthEight.LostHead DepthEight.ShortFace
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 1400000 in
theorem slot120 (g y : K) :
    scaledEntry g y 2 2 0=hor4 y (values g (pencilBank1 2 0)) := by
  change 40320*((-(-1))*model [Letter.hop g,Letter.mark (1-(g+2*(g*y))),Letter.mark (1-(g+g*y)),Letter.hop g] 2)=_
  norm_num [model,hor4,values,pencilBank1,IntegerPolyRootReplay.eval]
  ring

set_option maxHeartbeats 1400000 in
theorem slot121 (g y : K) :
    scaledEntry g y 2 2 1=hor4 y (values g (pencilBank1 2 1)) := by
  change 40320*((-(-1))*model [Letter.hop g,Letter.hop g,Letter.mark (1-(g+2*(g*y))),Letter.mark (1-(g+g*y)),Letter.hop g] 2)=_
  norm_num [model,hor4,values,pencilBank1,IntegerPolyRootReplay.eval]
  ring

set_option maxHeartbeats 1400000 in
theorem slot122 (g y : K) :
    scaledEntry g y 2 2 2=hor4 y (values g (pencilBank1 2 2)) := by
  change 40320*((-(-1))*model [Letter.hop g,Letter.mark 0,Letter.mark (1-(g+2*(g*y))),Letter.mark (1-(g+g*y)),Letter.hop g] 2)=_
  norm_num [model,hor4,values,pencilBank1,IntegerPolyRootReplay.eval]
  ring

end RKResearch.Certified.Graded.OrientedPencil
