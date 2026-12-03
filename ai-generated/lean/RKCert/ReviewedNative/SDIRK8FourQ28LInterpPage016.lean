module

public import RKCert.ReviewedNative.SDIRK8FourQ28LInterpPage015

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_bp0_8 : Form:=(prod lawC v_bp0_7 v_bsite0)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bp0_8 : check (poly cs) 11 1 r_bp0_8 v_bp0_8=true:=by decide
def s_bp0_8 (g z : K) : K:=((s_bp0_7 g z)*(s_bsite0 g z))
theorem h_bp0_8 (g z : K) (p : Point cs g z) : val v_bp0_8 g z=s_bp0_8 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bp0_8).symm
  simpa only [s_bp0_8,r_bp0_8,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bp0_7 g z p,h_bsite0 g z p] using v

def r_bp0_9 : Form:=(prod lawC v_bp0_8 v_bsite0)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bp0_9 : check (poly cs) 12 1 r_bp0_9 v_bp0_9=true:=by decide
def s_bp0_9 (g z : K) : K:=((s_bp0_8 g z)*(s_bsite0 g z))
theorem h_bp0_9 (g z : K) (p : Point cs g z) : val v_bp0_9 g z=s_bp0_9 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bp0_9).symm
  simpa only [s_bp0_9,r_bp0_9,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bp0_8 g z p,h_bsite0 g z p] using v

def r_bp0_10 : Form:=(prod lawC v_bp0_9 v_bsite0)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bp0_10 : check (poly cs) 13 1 r_bp0_10 v_bp0_10=true:=by decide
def s_bp0_10 (g z : K) : K:=((s_bp0_9 g z)*(s_bsite0 g z))
theorem h_bp0_10 (g z : K) (p : Point cs g z) : val v_bp0_10 g z=s_bp0_10 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bp0_10).symm
  simpa only [s_bp0_10,r_bp0_10,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bp0_9 g z p,h_bsite0 g z p] using v

def r_bsite1 : Form:=(minus (minus (castP [1]) D28R.v_g) D28R.v_h)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bsite1 : check (poly cs) 182 1 r_bsite1 v_bsite1=true:=by decide
def s_bsite1 (g z : K) : K:=((1-(Program.g (chart cs true g z)))-(Program.h (chart cs true g z)))
theorem h_bsite1 (g z : K) (p : Point cs g z) : val v_bsite1 g z=s_bsite1 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bsite1).symm
  simpa only [s_bsite1,r_bsite1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,D28R.h_g g z p,D28R.h_h g z p] using v

def r_bp1_1 : Form:=(prod lawC (castP [1]) v_bsite1)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bp1_1 : check (poly cs) 182 1 r_bp1_1 v_bp1_1=true:=by decide
def s_bp1_1 (g z : K) : K:=(1*(s_bsite1 g z))
theorem h_bp1_1 (g z : K) (p : Point cs g z) : val v_bp1_1 g z=s_bp1_1 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bp1_1).symm
  simpa only [s_bp1_1,r_bp1_1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,h_bsite1 g z p] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
