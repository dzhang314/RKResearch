module

public import RKCert.ReviewedNative.SDIRK8FourQ7ZInterpPage014

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ7ZInterp
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_bp0_3 : Form:=(prod lawC v_bp0_2 v_bsite0)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bp0_3 : check (poly cs) 24 1 r_bp0_3 v_bp0_3=true:=by decide
def s_bp0_3 (g z : K) : K:=((s_bp0_2 g z)*(s_bsite0 g z))
theorem h_bp0_3 (g z : K) (p : Point cs g z) : val v_bp0_3 g z=s_bp0_3 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bp0_3).symm
  simpa only [s_bp0_3,r_bp0_3,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bp0_2 g z p,h_bsite0 g z p] using v

def r_bp0_4 : Form:=(prod lawC v_bp0_3 v_bsite0)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bp0_4 : check (poly cs) 25 1 r_bp0_4 v_bp0_4=true:=by decide
def s_bp0_4 (g z : K) : K:=((s_bp0_3 g z)*(s_bsite0 g z))
theorem h_bp0_4 (g z : K) (p : Point cs g z) : val v_bp0_4 g z=s_bp0_4 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bp0_4).symm
  simpa only [s_bp0_4,r_bp0_4,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bp0_3 g z p,h_bsite0 g z p] using v

def r_bp0_5 : Form:=(prod lawC v_bp0_4 v_bsite0)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bp0_5 : check (poly cs) 26 1 r_bp0_5 v_bp0_5=true:=by decide
def s_bp0_5 (g z : K) : K:=((s_bp0_4 g z)*(s_bsite0 g z))
theorem h_bp0_5 (g z : K) (p : Point cs g z) : val v_bp0_5 g z=s_bp0_5 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bp0_5).symm
  simpa only [s_bp0_5,r_bp0_5,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bp0_4 g z p,h_bsite0 g z p] using v

def r_bp0_6 : Form:=(prod lawC v_bp0_5 v_bsite0)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bp0_6 : check (poly cs) 27 1 r_bp0_6 v_bp0_6=true:=by decide
def s_bp0_6 (g z : K) : K:=((s_bp0_5 g z)*(s_bsite0 g z))
theorem h_bp0_6 (g z : K) (p : Point cs g z) : val v_bp0_6 g z=s_bp0_6 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bp0_6).symm
  simpa only [s_bp0_6,r_bp0_6,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bp0_5 g z p,h_bsite0 g z p] using v

def r_bp0_7 : Form:=(prod lawC v_bp0_6 v_bsite0)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bp0_7 : check (poly cs) 45 1 r_bp0_7 v_bp0_7=true:=by decide
def s_bp0_7 (g z : K) : K:=((s_bp0_6 g z)*(s_bsite0 g z))
theorem h_bp0_7 (g z : K) (p : Point cs g z) : val v_bp0_7 g z=s_bp0_7 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bp0_7).symm
  simpa only [s_bp0_7,r_bp0_7,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bp0_6 g z p,h_bsite0 g z p] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ7ZInterp
