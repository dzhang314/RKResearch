module

public import RKCert.ReviewedNative.SDIRK8ShortPencilDet1
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.OrientedPencil
open GradedPathHeight GradedPathHeight.CubicPencil ShiftedWords ShiftedWords.Mirror DepthEight.LostHead DepthEight.ShortFace
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem all_cofactor_rows1 (i : Fin 12) :
    equalCheck (2^220) (mixedExpr m1 pencilU1 pencilL1 pencilV1 zeroSeq zeroSeq i)
      (.atom (rowTarget pencilTarget1 i))=true := by
  fin_cases i <;> decide

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem target_factor1 (g : K) :
    IntegerPolyRootReplay.eval pencilTarget1 g=
      14450688*g^7*IntegerPolyRootReplay.eval pencilThree1 g*IntegerPolyRootReplay.eval pencilTwelve1 g := by
  simp only [pencilTarget1,pencilThree1,pencilTwelve1,IntegerPolyRootReplay.eval]
  push_cast
  ring

theorem original_four1 (g y : K) (ng : g≠0)
    (m : rawM g (g*1) (g*y)=0) (l : shortL g (g*1) (g*y)=0) :
    IntegerPolyRootReplay.eval pencilThree1 g=0 ∨ IntegerPolyRootReplay.eval pencilTwelve1 g=0 := by
  have mass:=mass1 g y
  rw [m,mul_zero] at mass
  have hm:=(mul_eq_zero.mp mass.symm).resolve_left (pow_ne_zero 6 ng)
  have hl:=(read_det1 g y).symm.trans (gate_one g y ng l)
  have pad : hor10 y (values g pencilL1)=hor4 y (values g pencilL1):=by
    simp [hor10,hor4,values,pencilL1,IntegerPolyRootReplay.eval]
  have zz : hor10 y (values g zeroSeq)=0:=by simp [hor10,values,zeroSeq,IntegerPolyRootReplay.eval]
  have eq:=original_sum g y m1 pencilU1 pencilL1 pencilV1 zeroSeq zeroSeq pencilTarget1
    (fun i=>eq_of_packed g (all_cofactor_rows1 i))
  rw [hm,pad,hl,zz,zero_mul,zero_mul,zero_mul,add_zero,add_zero,target_factor1] at eq
  have c : (14450688:K)*g^7≠0:=mul_ne_zero (by norm_num) (pow_ne_zero 7 ng)
  simpa only [mul_eq_zero,c,false_or] using eq.symm

end RKResearch.Certified.Graded.OrientedPencil
