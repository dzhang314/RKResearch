module

public import RKCert.ReviewedNative.SDIRK8FourQ28LInterpPage021

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_bv2 : Form:=(together v_bu1 (prod lawC v_bsum v_bv1))
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bv2 : check (poly cs) 5 1 r_bv2 v_bv2=true:=by decide
def s_bv2 (g z : K) : K:=((s_bu1 g z)+((s_bsum g z)*(s_bv1 g z)))
theorem h_bv2 (g z : K) (p : Point cs g z) : val v_bv2 g z=s_bv2 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bv2).symm
  simpa only [s_bv2,r_bv2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bu1 g z p,h_bsum g z p,h_bv1 g z p] using v

def r_bu3 : Form:=(prod lawC v_bterm v_bv2)
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bu3 : check (poly cs) 711 1 r_bu3 v_bu3=true:=by decide
def s_bu3 (g z : K) : K:=((s_bterm g z)*(s_bv2 g z))
theorem h_bu3 (g z : K) (p : Point cs g z) : val v_bu3 g z=s_bu3 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bu3).symm
  simpa only [s_bu3,r_bu3,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bterm g z p,h_bv2 g z p] using v

def r_bv3 : Form:=(together v_bu2 (prod lawC v_bsum v_bv2))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bv3 : check (poly cs) 709 1 r_bv3 v_bv3=true:=by decide
def s_bv3 (g z : K) : K:=((s_bu2 g z)+((s_bsum g z)*(s_bv2 g z)))
theorem h_bv3 (g z : K) (p : Point cs g z) : val v_bv3 g z=s_bv3 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bv3).symm
  simpa only [s_bv3,r_bv3,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bu2 g z p,h_bsum g z p,h_bv2 g z p] using v

def r_bu4 : Form:=(prod lawC v_bterm v_bv3)
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bu4 : check (poly cs) 1369 27 r_bu4 v_bu4=true:=by decide
def s_bu4 (g z : K) : K:=((s_bterm g z)*(s_bv3 g z))
theorem h_bu4 (g z : K) (p : Point cs g z) : val v_bu4 g z=s_bu4 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bu4).symm
  simpa only [s_bu4,r_bu4,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bterm g z p,h_bv3 g z p] using v

def r_bv4 : Form:=(together v_bu3 (prod lawC v_bsum v_bv3))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bv4 : check (poly cs) 711 1 r_bv4 v_bv4=true:=by decide
def s_bv4 (g z : K) : K:=((s_bu3 g z)+((s_bsum g z)*(s_bv3 g z)))
theorem h_bv4 (g z : K) (p : Point cs g z) : val v_bv4 g z=s_bv4 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bv4).symm
  simpa only [s_bv4,r_bv4,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bu3 g z p,h_bsum g z p,h_bv3 g z p] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
