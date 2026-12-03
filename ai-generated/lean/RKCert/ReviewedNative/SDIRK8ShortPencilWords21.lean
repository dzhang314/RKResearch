module

public import RKCert.ReviewedNative.SDIRK8ShortPencilData2
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.OrientedPencil
open GradedPathHeight GradedPathHeight.CubicPencil ShiftedWords ShiftedWords.Mirror DepthEight.LostHead DepthEight.ShortFace
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 1400000 in
theorem slot210 (g y : K) :
    scaledEntry g y 1 1 0=hor4 y (values g (pencilBank2 1 0)) := by
  change 40320*((-1)*model [Letter.hop g,Letter.hop g,Letter.mark (1-(g+g*y)),Letter.hop g] 1)=_
  norm_num [model,hor4,values,pencilBank2,IntegerPolyRootReplay.eval]
  ring

set_option maxHeartbeats 1400000 in
theorem slot211 (g y : K) :
    scaledEntry g y 1 1 1=hor4 y (values g (pencilBank2 1 1)) := by
  change 40320*((-1)*model [Letter.hop g,Letter.hop g,Letter.hop g,Letter.mark (1-(g+g*y)),Letter.hop g] 1)=_
  norm_num [model,hor4,values,pencilBank2,IntegerPolyRootReplay.eval]
  ring

set_option maxHeartbeats 1400000 in
theorem slot212 (g y : K) :
    scaledEntry g y 1 1 2=hor4 y (values g (pencilBank2 1 2)) := by
  change 40320*((-1)*model [Letter.hop g,Letter.mark 0,Letter.hop g,Letter.mark (1-(g+g*y)),Letter.hop g] 1)=_
  norm_num [model,hor4,values,pencilBank2,IntegerPolyRootReplay.eval]
  ring

end RKResearch.Certified.Graded.OrientedPencil
