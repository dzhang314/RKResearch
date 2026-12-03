module

public import RKCert.ReviewedNative.SDIRK8ShortFaceGate1S
public import RKCert.ReviewedNative.SDIRK8ShortFaceGate1L
public import RKCert.ReviewedNative.SDIRK8ShortFaceRow10
public import RKCert.ReviewedNative.SDIRK8ShortFaceRow11
public import RKCert.ReviewedNative.SDIRK8ShortFaceRow12
public import RKCert.ReviewedNative.SDIRK8ShortFaceRow13
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.ShortFace
open LostHead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem sum1 (g x : K) : hor4 x (values g m1)*hor9 x (values g u1)+hor10 x (values g h1)*hor3 x (values g w1)+hor10 x (values g f1)*hor3 x (values g v1)=IntegerPolyRootReplay.eval target1 g := by
  apply original_sum
  intro i
  fin_cases i
  · exact eq_of_packed g packed1Row0
  · exact eq_of_packed g packed1Row1
  · exact eq_of_packed g packed1Row2
  · exact eq_of_packed g packed1Row3
  · exact eq_of_packed g packed1Row4
  · exact eq_of_packed g packed1Row5
  · exact eq_of_packed g packed1Row6
  · exact eq_of_packed g packed1Row7
  · exact eq_of_packed g packed1Row8
  · exact eq_of_packed g packed1Row9
  · exact eq_of_packed g packed1Row10
  · exact eq_of_packed g packed1Row11

set_option maxRecDepth 4096 in
theorem noFace1 (g v : K) (ng : g≠0) (m : rawM g (g*1) (g*v)=0)
    (f : localFlag false g (g*1) (g*v)=0) (h : localFlag true g (g*v) (g*1)=0) : False := by
  have vM:=mass1 g v
  rw [m,mul_zero] at vM
  have zM:=(mul_eq_zero.mp vM.symm).resolve_left (pow_ne_zero 6 ng)
  have z:=sum1 g v
  rw [zM,pay1L g v ng h,pay1S g v ng f,zero_mul,zero_add,zero_mul,zero_add,zero_mul] at z
  change 0=IntegerPolyRootReplay.eval (shift [1712115760167819541864178814718929176702846419248153742104567061289737936112295495712787331021945964968317364184137645509260843262419992185634573597633120189850034896878299150016062814144374830530266728156876505088] 30) g at z
  rw [eval_shift] at z
  have n : IntegerPolyRootReplay.eval [1712115760167819541864178814718929176702846419248153742104567061289737936112295495712787331021945964968317364184137645509260843262419992185634573597633120189850034896878299150016062814144374830530266728156876505088] g≠0:=by norm_num [IntegerPolyRootReplay.eval]
  exact (mul_ne_zero (pow_ne_zero _ ng) n) z.symm

end RKResearch.Certified.Graded.DepthEight.ShortFace
