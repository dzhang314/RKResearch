module

public import RKCert.ReviewedNative.SDIRK8FourQ28LInterpPage008

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_fv5 : Form:=(together v_fu4 (prod lawC v_fsum v_fv4))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fv5 : check (poly cs) 1230 1 r_fv5 v_fv5=true:=by decide
def s_fv5 (g z : K) : K:=((s_fu4 g z)+((s_fsum g z)*(s_fv4 g z)))
theorem h_fv5 (g z : K) (p : Point cs g z) : val v_fv5 g z=s_fv5 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fv5).symm
  simpa only [s_fv5,r_fv5,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fu4 g z p,h_fsum g z p,h_fv4 g z p] using v

def r_fu6 : Form:=(prod lawC v_fterm v_fv5)
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fu6 : check (poly cs) 1885 27 r_fu6 v_fu6=true:=by decide
def s_fu6 (g z : K) : K:=((s_fterm g z)*(s_fv5 g z))
theorem h_fu6 (g z : K) (p : Point cs g z) : val v_fu6 g z=s_fu6 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fu6).symm
  simpa only [s_fu6,r_fu6,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fterm g z p,h_fv5 g z p] using v

def r_fv6 : Form:=(together v_fu5 (prod lawC v_fsum v_fv5))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fv6 : check (poly cs) 1229 1 r_fv6 v_fv6=true:=by decide
def s_fv6 (g z : K) : K:=((s_fu5 g z)+((s_fsum g z)*(s_fv5 g z)))
theorem h_fv6 (g z : K) (p : Point cs g z) : val v_fv6 g z=s_fv6 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fv6).symm
  simpa only [s_fv6,r_fv6,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fu5 g z p,h_fsum g z p,h_fv5 g z p] using v

def r_fu7 : Form:=(prod lawC v_fterm v_fv6)
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fu7 : check (poly cs) 1879 27 r_fu7 v_fu7=true:=by decide
def s_fu7 (g z : K) : K:=((s_fterm g z)*(s_fv6 g z))
theorem h_fu7 (g z : K) (p : Point cs g z) : val v_fu7 g z=s_fu7 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fu7).symm
  simpa only [s_fu7,r_fu7,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fterm g z p,h_fv6 g z p] using v

def r_fv7 : Form:=(together v_fu6 (prod lawC v_fsum v_fv6))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fv7 : check (poly cs) 1741 1 r_fv7 v_fv7=true:=by decide
def s_fv7 (g z : K) : K:=((s_fu6 g z)+((s_fsum g z)*(s_fv6 g z)))
theorem h_fv7 (g z : K) (p : Point cs g z) : val v_fv7 g z=s_fv7 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fv7).symm
  simpa only [s_fv7,r_fv7,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fu6 g z p,h_fsum g z p,h_fv6 g z p] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
