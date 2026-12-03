module

public import RKCert.ReviewedNative.SDIRK8FourQ28LInterpPage020

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_bsum : Form:=(minus (castP [2]) (prod lawC (castP [4]) D28R.v_g))
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bsum : check (poly cs) 5 1 r_bsum v_bsum=true:=by decide
def s_bsum (g z : K) : K:=(2-(4*(Program.g (chart cs true g z))))
theorem h_bsum (g z : K) (p : Point cs g z) : val v_bsum g z=s_bsum g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bsum).symm
  simpa only [s_bsum,r_bsum,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,D28R.h_g g z p] using v

def r_bterm : Form:=(minus (minus (together (castP [-1]) (prod lawC (castP [4]) D28R.v_g)) (prod lawC (castP [2]) (pw lawC D28R.v_g 2))) D28R.v_root)
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bterm : check (poly cs) 709 1 r_bterm v_bterm=true:=by decide
def s_bterm (g z : K) : K:=(((-1+(4*(Program.g (chart cs true g z))))-(2*((Program.g (chart cs true g z))^2)))-(val D28R.v_root g z))
theorem h_bterm (g z : K) (p : Point cs g z) : val v_bterm g z=s_bterm g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bterm).symm
  simpa only [s_bterm,r_bterm,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,D28R.h_g g z p] using v

def r_bu1 : Form:=(prod lawC v_bterm (castP [0]))
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bu1 : check (poly cs) 1 1 r_bu1 v_bu1=true:=by decide
def s_bu1 (g z : K) : K:=((s_bterm g z)*0)
theorem h_bu1 (g z : K) (p : Point cs g z) : val v_bu1 g z=s_bu1 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bu1).symm
  simpa only [s_bu1,r_bu1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bterm g z p,int_val] using v

def r_bv1 : Form:=(together (castP [1]) (prod lawC v_bsum (castP [0])))
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bv1 : check (poly cs) 3 1 r_bv1 v_bv1=true:=by decide
def s_bv1 (g z : K) : K:=(1+((s_bsum g z)*0))
theorem h_bv1 (g z : K) (p : Point cs g z) : val v_bv1 g z=s_bv1 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bv1).symm
  simpa only [s_bv1,r_bv1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,h_bsum g z p] using v

def r_bu2 : Form:=(prod lawC v_bterm v_bv1)
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bu2 : check (poly cs) 709 1 r_bu2 v_bu2=true:=by decide
def s_bu2 (g z : K) : K:=((s_bterm g z)*(s_bv1 g z))
theorem h_bu2 (g z : K) (p : Point cs g z) : val v_bu2 g z=s_bu2 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bu2).symm
  simpa only [s_bu2,r_bu2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bterm g z p,h_bv1 g z p] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
