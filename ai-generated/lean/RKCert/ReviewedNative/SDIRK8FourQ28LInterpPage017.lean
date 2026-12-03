module

public import RKCert.ReviewedNative.SDIRK8FourQ28LInterpPage016

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_bp1_2 : Form:=(prod lawC v_bp1_1 v_bsite1)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bp1_2 : check (poly cs) 323 27 r_bp1_2 v_bp1_2=true:=by decide
def s_bp1_2 (g z : K) : K:=((s_bp1_1 g z)*(s_bsite1 g z))
theorem h_bp1_2 (g z : K) (p : Point cs g z) : val v_bp1_2 g z=s_bp1_2 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bp1_2).symm
  simpa only [s_bp1_2,r_bp1_2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bp1_1 g z p,h_bsite1 g z p] using v

def r_bp1_3 : Form:=(prod lawC v_bp1_2 v_bsite1)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bp1_3 : check (poly cs) 328 27 r_bp1_3 v_bp1_3=true:=by decide
def s_bp1_3 (g z : K) : K:=((s_bp1_2 g z)*(s_bsite1 g z))
theorem h_bp1_3 (g z : K) (p : Point cs g z) : val v_bp1_3 g z=s_bp1_3 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bp1_3).symm
  simpa only [s_bp1_3,r_bp1_3,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bp1_2 g z p,h_bsite1 g z p] using v

def r_bp1_4 : Form:=(prod lawC v_bp1_3 v_bsite1)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bp1_4 : check (poly cs) 331 27 r_bp1_4 v_bp1_4=true:=by decide
def s_bp1_4 (g z : K) : K:=((s_bp1_3 g z)*(s_bsite1 g z))
theorem h_bp1_4 (g z : K) (p : Point cs g z) : val v_bp1_4 g z=s_bp1_4 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bp1_4).symm
  simpa only [s_bp1_4,r_bp1_4,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bp1_3 g z p,h_bsite1 g z p] using v

def r_bp1_5 : Form:=(prod lawC v_bp1_4 v_bsite1)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bp1_5 : check (poly cs) 340 27 r_bp1_5 v_bp1_5=true:=by decide
def s_bp1_5 (g z : K) : K:=((s_bp1_4 g z)*(s_bsite1 g z))
theorem h_bp1_5 (g z : K) (p : Point cs g z) : val v_bp1_5 g z=s_bp1_5 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bp1_5).symm
  simpa only [s_bp1_5,r_bp1_5,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bp1_4 g z p,h_bsite1 g z p] using v

def r_bp1_6 : Form:=(prod lawC v_bp1_5 v_bsite1)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bp1_6 : check (poly cs) 351 27 r_bp1_6 v_bp1_6=true:=by decide
def s_bp1_6 (g z : K) : K:=((s_bp1_5 g z)*(s_bsite1 g z))
theorem h_bp1_6 (g z : K) (p : Point cs g z) : val v_bp1_6 g z=s_bp1_6 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bp1_6).symm
  simpa only [s_bp1_6,r_bp1_6,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bp1_5 g z p,h_bsite1 g z p] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
