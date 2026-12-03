module

public import RKCert.ReviewedNative.SDIRK8FourQ28LInterpPage007

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_fu3 : Form:=(prod lawC v_fterm v_fv2)
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fu3 : check (poly cs) 710 1 r_fu3 v_fu3=true:=by decide
def s_fu3 (g z : K) : K:=((s_fterm g z)*(s_fv2 g z))
theorem h_fu3 (g z : K) (p : Point cs g z) : val v_fu3 g z=s_fu3 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fu3).symm
  simpa only [s_fu3,r_fu3,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fterm g z p,h_fv2 g z p] using v

def r_fv3 : Form:=(together v_fu2 (prod lawC v_fsum v_fv2))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fv3 : check (poly cs) 709 1 r_fv3 v_fv3=true:=by decide
def s_fv3 (g z : K) : K:=((s_fu2 g z)+((s_fsum g z)*(s_fv2 g z)))
theorem h_fv3 (g z : K) (p : Point cs g z) : val v_fv3 g z=s_fv3 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fv3).symm
  simpa only [s_fv3,r_fv3,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fu2 g z p,h_fsum g z p,h_fv2 g z p] using v

def r_fu4 : Form:=(prod lawC v_fterm v_fv3)
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fu4 : check (poly cs) 1369 27 r_fu4 v_fu4=true:=by decide
def s_fu4 (g z : K) : K:=((s_fterm g z)*(s_fv3 g z))
theorem h_fu4 (g z : K) (p : Point cs g z) : val v_fu4 g z=s_fu4 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fu4).symm
  simpa only [s_fu4,r_fu4,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fterm g z p,h_fv3 g z p] using v

def r_fv4 : Form:=(together v_fu3 (prod lawC v_fsum v_fv3))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fv4 : check (poly cs) 711 1 r_fv4 v_fv4=true:=by decide
def s_fv4 (g z : K) : K:=((s_fu3 g z)+((s_fsum g z)*(s_fv3 g z)))
theorem h_fv4 (g z : K) (p : Point cs g z) : val v_fv4 g z=s_fv4 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fv4).symm
  simpa only [s_fv4,r_fv4,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fu3 g z p,h_fsum g z p,h_fv3 g z p] using v

def r_fu5 : Form:=(prod lawC v_fterm v_fv4)
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fu5 : check (poly cs) 1366 27 r_fu5 v_fu5=true:=by decide
def s_fu5 (g z : K) : K:=((s_fterm g z)*(s_fv4 g z))
theorem h_fu5 (g z : K) (p : Point cs g z) : val v_fu5 g z=s_fu5 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fu5).symm
  simpa only [s_fu5,r_fu5,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fterm g z p,h_fv4 g z p] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
