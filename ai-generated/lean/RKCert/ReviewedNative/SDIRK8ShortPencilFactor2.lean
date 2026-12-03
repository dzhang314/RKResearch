module

public import RKCert.ReviewedNative.SDIRK8ShortPencilDet2
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.OrientedPencil
open GradedPathHeight GradedPathHeight.CubicPencil ShiftedWords ShiftedWords.Mirror DepthEight.LostHead DepthEight.ShortFace
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem all_cofactor_rows2 (i : Fin 12) :
    equalCheck (2^220) (mixedExpr m2 pencilU2 pencilL2 pencilV2 zeroSeq zeroSeq i)
      (.atom (rowTarget pencilTarget2 i))=true := by
  fin_cases i <;> decide

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem target_factor2 (g : K) :
    IntegerPolyRootReplay.eval pencilTarget2 g=
      22759833600*g^7*IntegerPolyRootReplay.eval pencilThree2 g*IntegerPolyRootReplay.eval pencilTwelve2 g := by
  simp only [pencilTarget2,pencilThree2,pencilTwelve2,IntegerPolyRootReplay.eval]
  push_cast
  ring

theorem original_four2 (g y : K) (ng : g≠0)
    (m : rawM g (g*2) (g*y)=0) (l : shortL g (g*2) (g*y)=0) :
    IntegerPolyRootReplay.eval pencilThree2 g=0 ∨ IntegerPolyRootReplay.eval pencilTwelve2 g=0 := by
  have mass:=mass2 g y
  rw [m,mul_zero] at mass
  have hm:=(mul_eq_zero.mp mass.symm).resolve_left (pow_ne_zero 6 ng)
  have hl:=(read_det2 g y).symm.trans (gate_two g y ng l)
  have pad : hor10 y (values g pencilL2)=hor4 y (values g pencilL2):=by
    simp [hor10,hor4,values,pencilL2,IntegerPolyRootReplay.eval]
  have zz : hor10 y (values g zeroSeq)=0:=by simp [hor10,values,zeroSeq,IntegerPolyRootReplay.eval]
  have eq:=original_sum g y m2 pencilU2 pencilL2 pencilV2 zeroSeq zeroSeq pencilTarget2
    (fun i=>eq_of_packed g (all_cofactor_rows2 i))
  rw [hm,pad,hl,zz,zero_mul,zero_mul,zero_mul,add_zero,add_zero,target_factor2] at eq
  have c : (22759833600:K)*g^7≠0:=mul_ne_zero (by norm_num) (pow_ne_zero 7 ng)
  simpa only [mul_eq_zero,c,false_or] using eq.symm

end RKResearch.Certified.Graded.OrientedPencil
