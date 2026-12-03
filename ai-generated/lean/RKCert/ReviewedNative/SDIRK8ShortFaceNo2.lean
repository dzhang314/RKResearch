module

public import RKCert.ReviewedNative.SDIRK8ShortFaceGate2S
public import RKCert.ReviewedNative.SDIRK8ShortFaceGate2L
public import RKCert.ReviewedNative.SDIRK8ShortFaceRow20
public import RKCert.ReviewedNative.SDIRK8ShortFaceRow21
public import RKCert.ReviewedNative.SDIRK8ShortFaceRow22
public import RKCert.ReviewedNative.SDIRK8ShortFaceRow23
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.ShortFace
open LostHead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem sum2 (g x : K) : hor4 x (values g m2)*hor9 x (values g u2)+hor10 x (values g h2)*hor3 x (values g w2)+hor10 x (values g f2)*hor3 x (values g v2)=IntegerPolyRootReplay.eval target2 g := by
  apply original_sum
  intro i
  fin_cases i
  · exact eq_of_packed g packed2Row0
  · exact eq_of_packed g packed2Row1
  · exact eq_of_packed g packed2Row2
  · exact eq_of_packed g packed2Row3
  · exact eq_of_packed g packed2Row4
  · exact eq_of_packed g packed2Row5
  · exact eq_of_packed g packed2Row6
  · exact eq_of_packed g packed2Row7
  · exact eq_of_packed g packed2Row8
  · exact eq_of_packed g packed2Row9
  · exact eq_of_packed g packed2Row10
  · exact eq_of_packed g packed2Row11

set_option maxRecDepth 4096 in
theorem noFace2 (g v : K) (ng : g≠0) (m : rawM g (g*2) (g*v)=0)
    (f : localFlag false g (g*2) (g*v)=0) (h : localFlag true g (g*v) (g*2)=0) : False := by
  have vM:=mass2 g v
  rw [m,mul_zero] at vM
  have zM:=(mul_eq_zero.mp vM.symm).resolve_left (pow_ne_zero 6 ng)
  have z:=sum2 g v
  rw [zM,pay2L g v ng h,pay2S g v ng f,zero_mul,zero_add,zero_mul,zero_add,zero_mul] at z
  change 0=IntegerPolyRootReplay.eval (shift [1493019114625123493696712017820636505849291442571398050415184541463932075060359893648843649216121047678414330973598515200] 45) g at z
  rw [eval_shift] at z
  have n : IntegerPolyRootReplay.eval [1493019114625123493696712017820636505849291442571398050415184541463932075060359893648843649216121047678414330973598515200] g≠0:=by norm_num [IntegerPolyRootReplay.eval]
  exact (mul_ne_zero (pow_ne_zero _ ng) n) z.symm

end RKResearch.Certified.Graded.DepthEight.ShortFace
