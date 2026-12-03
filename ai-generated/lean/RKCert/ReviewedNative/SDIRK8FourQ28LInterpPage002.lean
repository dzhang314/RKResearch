module

public import RKCert.ReviewedNative.SDIRK8FourQ28LInterpPage001

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_fp0_9 : Form:=(prod lawC v_fp0_8 v_fsite0)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fp0_9 : check (poly cs) 3 1 r_fp0_9 v_fp0_9=true:=by decide
def s_fp0_9 (g z : K) : K:=((s_fp0_8 g z)*(s_fsite0 g z))
theorem h_fp0_9 (g z : K) (p : Point cs g z) : val v_fp0_9 g z=s_fp0_9 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fp0_9).symm
  simpa only [s_fp0_9,r_fp0_9,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fp0_8 g z p,h_fsite0 g z p] using v

def r_fp0_10 : Form:=(prod lawC v_fp0_9 v_fsite0)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fp0_10 : check (poly cs) 3 1 r_fp0_10 v_fp0_10=true:=by decide
def s_fp0_10 (g z : K) : K:=((s_fp0_9 g z)*(s_fsite0 g z))
theorem h_fp0_10 (g z : K) (p : Point cs g z) : val v_fp0_10 g z=s_fp0_10 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fp0_10).symm
  simpa only [s_fp0_10,r_fp0_10,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fp0_9 g z p,h_fsite0 g z p] using v

def r_fsite1 : Form:=(together D28F.v_g D28F.v_h)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fsite1 : check (poly cs) 182 1 r_fsite1 v_fsite1=true:=by decide
def s_fsite1 (g z : K) : K:=((Program.g (chart cs false g z))+(Program.h (chart cs false g z)))
theorem h_fsite1 (g z : K) (p : Point cs g z) : val v_fsite1 g z=s_fsite1 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fsite1).symm
  simpa only [s_fsite1,r_fsite1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,D28F.h_g g z p,D28F.h_h g z p] using v

def r_fp1_1 : Form:=(prod lawC (castP [1]) v_fsite1)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fp1_1 : check (poly cs) 182 1 r_fp1_1 v_fp1_1=true:=by decide
def s_fp1_1 (g z : K) : K:=(1*(s_fsite1 g z))
theorem h_fp1_1 (g z : K) (p : Point cs g z) : val v_fp1_1 g z=s_fp1_1 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fp1_1).symm
  simpa only [s_fp1_1,r_fp1_1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,h_fsite1 g z p] using v

def r_fp1_2 : Form:=(prod lawC v_fp1_1 v_fsite1)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fp1_2 : check (poly cs) 323 27 r_fp1_2 v_fp1_2=true:=by decide
def s_fp1_2 (g z : K) : K:=((s_fp1_1 g z)*(s_fsite1 g z))
theorem h_fp1_2 (g z : K) (p : Point cs g z) : val v_fp1_2 g z=s_fp1_2 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fp1_2).symm
  simpa only [s_fp1_2,r_fp1_2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fp1_1 g z p,h_fsite1 g z p] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
