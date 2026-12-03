module

public import RKCert.ReviewedNative.SDIRK8FourQ28ZInterpPage017

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28ZInterp
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_bp1_7 : Form:=(prod lawC v_bp1_6 v_bsite1)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bp1_7 : check (poly cs) 355 27 r_bp1_7 v_bp1_7=true:=by decide
def s_bp1_7 (g z : K) : K:=((s_bp1_6 g z)*(s_bsite1 g z))
theorem h_bp1_7 (g z : K) (p : Point cs g z) : val v_bp1_7 g z=s_bp1_7 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bp1_7).symm
  simpa only [s_bp1_7,r_bp1_7,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bp1_6 g z p,h_bsite1 g z p] using v

def r_bp1_8 : Form:=(prod lawC v_bp1_7 v_bsite1)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bp1_8 : check (poly cs) 358 27 r_bp1_8 v_bp1_8=true:=by decide
def s_bp1_8 (g z : K) : K:=((s_bp1_7 g z)*(s_bsite1 g z))
theorem h_bp1_8 (g z : K) (p : Point cs g z) : val v_bp1_8 g z=s_bp1_8 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bp1_8).symm
  simpa only [s_bp1_8,r_bp1_8,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bp1_7 g z p,h_bsite1 g z p] using v

def r_bp1_9 : Form:=(prod lawC v_bp1_8 v_bsite1)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bp1_9 : check (poly cs) 366 27 r_bp1_9 v_bp1_9=true:=by decide
def s_bp1_9 (g z : K) : K:=((s_bp1_8 g z)*(s_bsite1 g z))
theorem h_bp1_9 (g z : K) (p : Point cs g z) : val v_bp1_9 g z=s_bp1_9 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bp1_9).symm
  simpa only [s_bp1_9,r_bp1_9,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bp1_8 g z p,h_bsite1 g z p] using v

def r_bp1_10 : Form:=(prod lawC v_bp1_9 v_bsite1)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bp1_10 : check (poly cs) 379 27 r_bp1_10 v_bp1_10=true:=by decide
def s_bp1_10 (g z : K) : K:=((s_bp1_9 g z)*(s_bsite1 g z))
theorem h_bp1_10 (g z : K) (p : Point cs g z) : val v_bp1_10 g z=s_bp1_10 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bp1_10).symm
  simpa only [s_bp1_10,r_bp1_10,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bp1_9 g z p,h_bsite1 g z p] using v

def r_bsite2 : Form:=(minus (minus (castP [1]) D28R.v_g) D28R.v_j)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bsite2 : check (poly cs) 181 1 r_bsite2 v_bsite2=true:=by decide
def s_bsite2 (g z : K) : K:=((1-(Program.g (chart cs true g z)))-(Program.j (chart cs true g z)))
theorem h_bsite2 (g z : K) (p : Point cs g z) : val v_bsite2 g z=s_bsite2 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bsite2).symm
  simpa only [s_bsite2,r_bsite2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,D28R.h_g g z p,D28R.h_j g z p] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28ZInterp
