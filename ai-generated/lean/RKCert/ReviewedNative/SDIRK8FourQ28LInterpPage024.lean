module

public import RKCert.ReviewedNative.SDIRK8FourQ28LInterpPage023

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_bv7 : Form:=(together v_bu6 (prod lawC v_bsum v_bv6))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bv7 : check (poly cs) 1746 1 r_bv7 v_bv7=true:=by decide
def s_bv7 (g z : K) : K:=((s_bu6 g z)+((s_bsum g z)*(s_bv6 g z)))
theorem h_bv7 (g z : K) (p : Point cs g z) : val v_bv7 g z=s_bv7 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bv7).symm
  simpa only [s_bv7,r_bv7,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bu6 g z p,h_bsum g z p,h_bv6 g z p] using v

def r_bu8 : Form:=(prod lawC v_bterm v_bv7)
set_option exponentiation.threshold 4096 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bu8 : check (poly cs) 2401 27 r_bu8 v_bu8=true:=by decide
def s_bu8 (g z : K) : K:=((s_bterm g z)*(s_bv7 g z))
theorem h_bu8 (g z : K) (p : Point cs g z) : val v_bu8 g z=s_bu8 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bu8).symm
  simpa only [s_bu8,r_bu8,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bterm g z p,h_bv7 g z p] using v

def r_bv8 : Form:=(together v_bu7 (prod lawC v_bsum v_bv7))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bv8 : check (poly cs) 1745 1 r_bv8 v_bv8=true:=by decide
def s_bv8 (g z : K) : K:=((s_bu7 g z)+((s_bsum g z)*(s_bv7 g z)))
theorem h_bv8 (g z : K) (p : Point cs g z) : val v_bv8 g z=s_bv8 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bv8).symm
  simpa only [s_bv8,r_bv8,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bu7 g z p,h_bsum g z p,h_bv7 g z p] using v

def r_bu9 : Form:=(prod lawC v_bterm v_bv8)
set_option exponentiation.threshold 4096 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bu9 : check (poly cs) 2399 27 r_bu9 v_bu9=true:=by decide
def s_bu9 (g z : K) : K:=((s_bterm g z)*(s_bv8 g z))
theorem h_bu9 (g z : K) (p : Point cs g z) : val v_bu9 g z=s_bu9 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bu9).symm
  simpa only [s_bu9,r_bu9,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bterm g z p,h_bv8 g z p] using v

def r_bv9 : Form:=(together v_bu8 (prod lawC v_bsum v_bv8))
set_option exponentiation.threshold 4096 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bv9 : check (poly cs) 2259 1 r_bv9 v_bv9=true:=by decide
def s_bv9 (g z : K) : K:=((s_bu8 g z)+((s_bsum g z)*(s_bv8 g z)))
theorem h_bv9 (g z : K) (p : Point cs g z) : val v_bv9 g z=s_bv9 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bv9).symm
  simpa only [s_bv9,r_bv9,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bu8 g z p,h_bsum g z p,h_bv8 g z p] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
