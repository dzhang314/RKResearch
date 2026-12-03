module

public import RKCert.ReviewedNative.SDIRK8FourQ28LInterpPage018

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_bp2_1 : Form:=(prod lawC (castP [1]) v_bsite2)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bp2_1 : check (poly cs) 181 1 r_bp2_1 v_bp2_1=true:=by decide
def s_bp2_1 (g z : K) : K:=(1*(s_bsite2 g z))
theorem h_bp2_1 (g z : K) (p : Point cs g z) : val v_bp2_1 g z=s_bp2_1 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bp2_1).symm
  simpa only [s_bp2_1,r_bp2_1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,h_bsite2 g z p] using v

def r_bp2_2 : Form:=(prod lawC v_bp2_1 v_bsite2)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bp2_2 : check (poly cs) 323 27 r_bp2_2 v_bp2_2=true:=by decide
def s_bp2_2 (g z : K) : K:=((s_bp2_1 g z)*(s_bsite2 g z))
theorem h_bp2_2 (g z : K) (p : Point cs g z) : val v_bp2_2 g z=s_bp2_2 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bp2_2).symm
  simpa only [s_bp2_2,r_bp2_2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bp2_1 g z p,h_bsite2 g z p] using v

def r_bp2_3 : Form:=(prod lawC v_bp2_2 v_bsite2)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bp2_3 : check (poly cs) 326 27 r_bp2_3 v_bp2_3=true:=by decide
def s_bp2_3 (g z : K) : K:=((s_bp2_2 g z)*(s_bsite2 g z))
theorem h_bp2_3 (g z : K) (p : Point cs g z) : val v_bp2_3 g z=s_bp2_3 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bp2_3).symm
  simpa only [s_bp2_3,r_bp2_3,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bp2_2 g z p,h_bsite2 g z p] using v

def r_bp2_4 : Form:=(prod lawC v_bp2_3 v_bsite2)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bp2_4 : check (poly cs) 329 27 r_bp2_4 v_bp2_4=true:=by decide
def s_bp2_4 (g z : K) : K:=((s_bp2_3 g z)*(s_bsite2 g z))
theorem h_bp2_4 (g z : K) (p : Point cs g z) : val v_bp2_4 g z=s_bp2_4 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bp2_4).symm
  simpa only [s_bp2_4,r_bp2_4,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bp2_3 g z p,h_bsite2 g z p] using v

def r_bp2_5 : Form:=(prod lawC v_bp2_4 v_bsite2)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bp2_5 : check (poly cs) 339 27 r_bp2_5 v_bp2_5=true:=by decide
def s_bp2_5 (g z : K) : K:=((s_bp2_4 g z)*(s_bsite2 g z))
theorem h_bp2_5 (g z : K) (p : Point cs g z) : val v_bp2_5 g z=s_bp2_5 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bp2_5).symm
  simpa only [s_bp2_5,r_bp2_5,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bp2_4 g z p,h_bsite2 g z p] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
