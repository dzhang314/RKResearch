module

public import RKCert.ReviewedNative.SDIRK8FourQ28LInterpPage009

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_fu8 : Form:=(prod lawC v_fterm v_fv7)
set_option exponentiation.threshold 4096 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fu8 : check (poly cs) 2393 27 r_fu8 v_fu8=true:=by decide
def s_fu8 (g z : K) : K:=((s_fterm g z)*(s_fv7 g z))
theorem h_fu8 (g z : K) (p : Point cs g z) : val v_fu8 g z=s_fu8 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fu8).symm
  simpa only [s_fu8,r_fu8,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fterm g z p,h_fv7 g z p] using v

def r_fv8 : Form:=(together v_fu7 (prod lawC v_fsum v_fv7))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fv8 : check (poly cs) 1738 1 r_fv8 v_fv8=true:=by decide
def s_fv8 (g z : K) : K:=((s_fu7 g z)+((s_fsum g z)*(s_fv7 g z)))
theorem h_fv8 (g z : K) (p : Point cs g z) : val v_fv8 g z=s_fv8 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fv8).symm
  simpa only [s_fv8,r_fv8,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fu7 g z p,h_fsum g z p,h_fv7 g z p] using v

def r_fu9 : Form:=(prod lawC v_fterm v_fv8)
set_option exponentiation.threshold 4096 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fu9 : check (poly cs) 2390 27 r_fu9 v_fu9=true:=by decide
def s_fu9 (g z : K) : K:=((s_fterm g z)*(s_fv8 g z))
theorem h_fu9 (g z : K) (p : Point cs g z) : val v_fu9 g z=s_fu9 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fu9).symm
  simpa only [s_fu9,r_fu9,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fterm g z p,h_fv8 g z p] using v

def r_fv9 : Form:=(together v_fu8 (prod lawC v_fsum v_fv8))
set_option exponentiation.threshold 4096 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fv9 : check (poly cs) 2251 1 r_fv9 v_fv9=true:=by decide
def s_fv9 (g z : K) : K:=((s_fu8 g z)+((s_fsum g z)*(s_fv8 g z)))
theorem h_fv9 (g z : K) (p : Point cs g z) : val v_fv9 g z=s_fv9 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fv9).symm
  simpa only [s_fv9,r_fv9,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fu8 g z p,h_fsum g z p,h_fv8 g z p] using v

def r_fu10 : Form:=(prod lawC v_fterm v_fv9)
set_option exponentiation.threshold 4096 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fu10 : check (poly cs) 2906 27 r_fu10 v_fu10=true:=by decide
def s_fu10 (g z : K) : K:=((s_fterm g z)*(s_fv9 g z))
theorem h_fu10 (g z : K) (p : Point cs g z) : val v_fu10 g z=s_fu10 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fu10).symm
  simpa only [s_fu10,r_fu10,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fterm g z p,h_fv9 g z p] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
