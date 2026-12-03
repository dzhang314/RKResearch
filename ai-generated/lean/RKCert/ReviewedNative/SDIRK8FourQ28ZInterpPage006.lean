module

public import RKCert.ReviewedNative.SDIRK8FourQ28ZInterpPage005

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28ZInterp
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_fp2_7 : Form:=(prod lawC v_fp2_6 v_fsite2)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fp2_7 : check (poly cs) 347 27 r_fp2_7 v_fp2_7=true:=by decide
def s_fp2_7 (g z : K) : K:=((s_fp2_6 g z)*(s_fsite2 g z))
theorem h_fp2_7 (g z : K) (p : Point cs g z) : val v_fp2_7 g z=s_fp2_7 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fp2_7).symm
  simpa only [s_fp2_7,r_fp2_7,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fp2_6 g z p,h_fsite2 g z p] using v

def r_fp2_8 : Form:=(prod lawC v_fp2_7 v_fsite2)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fp2_8 : check (poly cs) 353 27 r_fp2_8 v_fp2_8=true:=by decide
def s_fp2_8 (g z : K) : K:=((s_fp2_7 g z)*(s_fsite2 g z))
theorem h_fp2_8 (g z : K) (p : Point cs g z) : val v_fp2_8 g z=s_fp2_8 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fp2_8).symm
  simpa only [s_fp2_8,r_fp2_8,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fp2_7 g z p,h_fsite2 g z p] using v

def r_fp2_9 : Form:=(prod lawC v_fp2_8 v_fsite2)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fp2_9 : check (poly cs) 358 27 r_fp2_9 v_fp2_9=true:=by decide
def s_fp2_9 (g z : K) : K:=((s_fp2_8 g z)*(s_fsite2 g z))
theorem h_fp2_9 (g z : K) (p : Point cs g z) : val v_fp2_9 g z=s_fp2_9 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fp2_9).symm
  simpa only [s_fp2_9,r_fp2_9,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fp2_8 g z p,h_fsite2 g z p] using v

def r_fp2_10 : Form:=(prod lawC v_fp2_9 v_fsite2)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fp2_10 : check (poly cs) 364 27 r_fp2_10 v_fp2_10=true:=by decide
def s_fp2_10 (g z : K) : K:=((s_fp2_9 g z)*(s_fsite2 g z))
theorem h_fp2_10 (g z : K) (p : Point cs g z) : val v_fp2_10 g z=s_fp2_10 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fp2_10).symm
  simpa only [s_fp2_10,r_fp2_10,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fp2_9 g z p,h_fsite2 g z p] using v

def r_fsum : Form:=(prod lawC (castP [4]) D28F.v_g)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fsum : check (poly cs) 5 1 r_fsum v_fsum=true:=by decide
def s_fsum (g z : K) : K:=(4*(Program.g (chart cs false g z)))
theorem h_fsum (g z : K) (p : Point cs g z) : val v_fsum g z=s_fsum g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fsum).symm
  simpa only [s_fsum,r_fsum,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,D28F.h_g g z p] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28ZInterp
