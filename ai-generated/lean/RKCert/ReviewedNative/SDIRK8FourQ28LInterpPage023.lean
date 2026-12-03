module

public import RKCert.ReviewedNative.SDIRK8FourQ28LInterpPage022

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_bu5 : Form:=(prod lawC v_bterm v_bv4)
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bu5 : check (poly cs) 1369 27 r_bu5 v_bu5=true:=by decide
def s_bu5 (g z : K) : K:=((s_bterm g z)*(s_bv4 g z))
theorem h_bu5 (g z : K) (p : Point cs g z) : val v_bu5 g z=s_bu5 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bu5).symm
  simpa only [s_bu5,r_bu5,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bterm g z p,h_bv4 g z p] using v

def r_bv5 : Form:=(together v_bu4 (prod lawC v_bsum v_bv4))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bv5 : check (poly cs) 1232 1 r_bv5 v_bv5=true:=by decide
def s_bv5 (g z : K) : K:=((s_bu4 g z)+((s_bsum g z)*(s_bv4 g z)))
theorem h_bv5 (g z : K) (p : Point cs g z) : val v_bv5 g z=s_bv5 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bv5).symm
  simpa only [s_bv5,r_bv5,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bu4 g z p,h_bsum g z p,h_bv4 g z p] using v

def r_bu6 : Form:=(prod lawC v_bterm v_bv5)
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bu6 : check (poly cs) 1889 27 r_bu6 v_bu6=true:=by decide
def s_bu6 (g z : K) : K:=((s_bterm g z)*(s_bv5 g z))
theorem h_bu6 (g z : K) (p : Point cs g z) : val v_bu6 g z=s_bu6 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bu6).symm
  simpa only [s_bu6,r_bu6,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bterm g z p,h_bv5 g z p] using v

def r_bv6 : Form:=(together v_bu5 (prod lawC v_bsum v_bv5))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bv6 : check (poly cs) 1234 1 r_bv6 v_bv6=true:=by decide
def s_bv6 (g z : K) : K:=((s_bu5 g z)+((s_bsum g z)*(s_bv5 g z)))
theorem h_bv6 (g z : K) (p : Point cs g z) : val v_bv6 g z=s_bv6 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bv6).symm
  simpa only [s_bv6,r_bv6,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bu5 g z p,h_bsum g z p,h_bv5 g z p] using v

def r_bu7 : Form:=(prod lawC v_bterm v_bv6)
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bu7 : check (poly cs) 1887 27 r_bu7 v_bu7=true:=by decide
def s_bu7 (g z : K) : K:=((s_bterm g z)*(s_bv6 g z))
theorem h_bu7 (g z : K) (p : Point cs g z) : val v_bu7 g z=s_bu7 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bu7).symm
  simpa only [s_bu7,r_bu7,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bterm g z p,h_bv6 g z p] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
