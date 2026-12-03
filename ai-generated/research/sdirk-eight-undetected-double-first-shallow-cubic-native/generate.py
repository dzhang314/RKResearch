from ast import literal_eval
from pathlib import Path
import re,sys,math
from flint import fmpq_poly as P
s=Path(sys.argv[1]);leg=s/'SDIRK8DepthSevenRealDiagonals.lean';o=Path(sys.argv[2])
gaussian=P([1,-20,90,-140,70]);h=P(literal_eval(re.search(r'def d42 : List Int := (\[[^\n]+\])',leg.read_text()).group(1)))
unit,a,b=gaussian.xgcd(h);assert unit==1
den=math.lcm(int(a.denom()),int(b.denom()))
A=[int(c) for c in a*den];B=[int(c) for c in b*den]
assert P(A)*gaussian+P(B)*h==den
src="""module

public import RKCert.ReviewedNative.SDIRK8QuarticLegendrePure
public import RKCert.ReviewedNative.SDIRK8DepthSevenRealDiagonals
public import RKCert.ReviewedNative.IntegerPolyRootReplay
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.MidpointFour
open IntegerPolyRootReplay RKCert.Portable.SDIRK8DepthSevenRealDiagonals
private def f : ZP := [1,-20,90,-140,70]
private def left : ZP := LEFT
private def right : ZP := RIGHT
private def den : ℤ := CONSTANT

set_option maxRecDepth 4096 in
private theorem identity : zeroed (sub (add (mul left f) (mul right d42)) [den])=true := by decide

/-- Every original d42 fibre avoids the fourth Gaussian clock,
also after reflection. No reduction at a physical tableau is needed. -/
theorem nonzero_reflected {K : Type*} [Field K] [CharZero K] (g : K) (rt : eval d42 g=0) :
    gauss (1-g)≠0 := by
  intro hit
  have e : eval f g=gauss (1-g):=by norm_num [f,eval,gauss];ring
  have z:=eval_zeroed identity g
  rw [eval_sub,eval_add,eval_mul,eval_mul,rt,e,hit,mul_zero,mul_zero,zero_add] at z
  simp only [eval,mul_zero,add_zero,zero_sub,neg_eq_zero] at z
  exact (show (den:K)≠0 by exact_mod_cast (by decide : den≠0)) z

end RKResearch.Certified.Graded.MidpointFour
"""
(o/'SDIRK8FortyTwoNonGaussian.lean').write_text(src.replace('LEFT',str(A)).replace('RIGHT',str(B)).replace('CONSTANT',str(den)))
print('degrees',h.degree(),gaussian.degree(),len(A)-1,len(B)-1,'integer unit bits',den.bit_length())
