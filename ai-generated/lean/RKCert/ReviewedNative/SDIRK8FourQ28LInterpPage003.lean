module

public import RKCert.ReviewedNative.SDIRK8FourQ28LInterpPage002

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_fp1_3 : Form:=(prod lawC v_fp1_2 v_fsite1)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fp1_3 : check (poly cs) 327 27 r_fp1_3 v_fp1_3=true:=by decide
def s_fp1_3 (g z : K) : K:=((s_fp1_2 g z)*(s_fsite1 g z))
theorem h_fp1_3 (g z : K) (p : Point cs g z) : val v_fp1_3 g z=s_fp1_3 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fp1_3).symm
  simpa only [s_fp1_3,r_fp1_3,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fp1_2 g z p,h_fsite1 g z p] using v

def r_fp1_4 : Form:=(prod lawC v_fp1_3 v_fsite1)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fp1_4 : check (poly cs) 329 27 r_fp1_4 v_fp1_4=true:=by decide
def s_fp1_4 (g z : K) : K:=((s_fp1_3 g z)*(s_fsite1 g z))
theorem h_fp1_4 (g z : K) (p : Point cs g z) : val v_fp1_4 g z=s_fp1_4 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fp1_4).symm
  simpa only [s_fp1_4,r_fp1_4,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fp1_3 g z p,h_fsite1 g z p] using v

def r_fp1_5 : Form:=(prod lawC v_fp1_4 v_fsite1)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fp1_5 : check (poly cs) 338 27 r_fp1_5 v_fp1_5=true:=by decide
def s_fp1_5 (g z : K) : K:=((s_fp1_4 g z)*(s_fsite1 g z))
theorem h_fp1_5 (g z : K) (p : Point cs g z) : val v_fp1_5 g z=s_fp1_5 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fp1_5).symm
  simpa only [s_fp1_5,r_fp1_5,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fp1_4 g z p,h_fsite1 g z p] using v

def r_fp1_6 : Form:=(prod lawC v_fp1_5 v_fsite1)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fp1_6 : check (poly cs) 348 27 r_fp1_6 v_fp1_6=true:=by decide
def s_fp1_6 (g z : K) : K:=((s_fp1_5 g z)*(s_fsite1 g z))
theorem h_fp1_6 (g z : K) (p : Point cs g z) : val v_fp1_6 g z=s_fp1_6 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fp1_6).symm
  simpa only [s_fp1_6,r_fp1_6,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fp1_5 g z p,h_fsite1 g z p] using v

def r_fp1_7 : Form:=(prod lawC v_fp1_6 v_fsite1)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fp1_7 : check (poly cs) 351 27 r_fp1_7 v_fp1_7=true:=by decide
def s_fp1_7 (g z : K) : K:=((s_fp1_6 g z)*(s_fsite1 g z))
theorem h_fp1_7 (g z : K) (p : Point cs g z) : val v_fp1_7 g z=s_fp1_7 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fp1_7).symm
  simpa only [s_fp1_7,r_fp1_7,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fp1_6 g z p,h_fsite1 g z p] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
