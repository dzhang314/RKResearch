module

public import RKCert.ReviewedNative.SDIRK8FourQ28LInterpPage019

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_bp2_6 : Form:=(prod lawC v_bp2_5 v_bsite2)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bp2_6 : check (poly cs) 345 27 r_bp2_6 v_bp2_6=true:=by decide
def s_bp2_6 (g z : K) : K:=((s_bp2_5 g z)*(s_bsite2 g z))
theorem h_bp2_6 (g z : K) (p : Point cs g z) : val v_bp2_6 g z=s_bp2_6 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bp2_6).symm
  simpa only [s_bp2_6,r_bp2_6,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bp2_5 g z p,h_bsite2 g z p] using v

def r_bp2_7 : Form:=(prod lawC v_bp2_6 v_bsite2)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bp2_7 : check (poly cs) 346 27 r_bp2_7 v_bp2_7=true:=by decide
def s_bp2_7 (g z : K) : K:=((s_bp2_6 g z)*(s_bsite2 g z))
theorem h_bp2_7 (g z : K) (p : Point cs g z) : val v_bp2_7 g z=s_bp2_7 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bp2_7).symm
  simpa only [s_bp2_7,r_bp2_7,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bp2_6 g z p,h_bsite2 g z p] using v

def r_bp2_8 : Form:=(prod lawC v_bp2_7 v_bsite2)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bp2_8 : check (poly cs) 353 27 r_bp2_8 v_bp2_8=true:=by decide
def s_bp2_8 (g z : K) : K:=((s_bp2_7 g z)*(s_bsite2 g z))
theorem h_bp2_8 (g z : K) (p : Point cs g z) : val v_bp2_8 g z=s_bp2_8 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bp2_8).symm
  simpa only [s_bp2_8,r_bp2_8,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bp2_7 g z p,h_bsite2 g z p] using v

def r_bp2_9 : Form:=(prod lawC v_bp2_8 v_bsite2)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bp2_9 : check (poly cs) 358 27 r_bp2_9 v_bp2_9=true:=by decide
def s_bp2_9 (g z : K) : K:=((s_bp2_8 g z)*(s_bsite2 g z))
theorem h_bp2_9 (g z : K) (p : Point cs g z) : val v_bp2_9 g z=s_bp2_9 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bp2_9).symm
  simpa only [s_bp2_9,r_bp2_9,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bp2_8 g z p,h_bsite2 g z p] using v

def r_bp2_10 : Form:=(prod lawC v_bp2_9 v_bsite2)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bp2_10 : check (poly cs) 364 27 r_bp2_10 v_bp2_10=true:=by decide
def s_bp2_10 (g z : K) : K:=((s_bp2_9 g z)*(s_bsite2 g z))
theorem h_bp2_10 (g z : K) (p : Point cs g z) : val v_bp2_10 g z=s_bp2_10 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bp2_10).symm
  simpa only [s_bp2_10,r_bp2_10,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bp2_9 g z p,h_bsite2 g z p] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
