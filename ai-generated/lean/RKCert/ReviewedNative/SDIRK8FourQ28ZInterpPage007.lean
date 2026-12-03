module

public import RKCert.ReviewedNative.SDIRK8FourQ28ZInterpPage006

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28ZInterp
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_fterm : Form:=(minus (prod lawC (castP [-2]) (pw lawC D28F.v_g 2)) D28F.v_root)
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fterm : check (poly cs) 709 1 r_fterm v_fterm=true:=by decide
def s_fterm (g z : K) : K:=((-2*((Program.g (chart cs false g z))^2))-(val D28F.v_root g z))
theorem h_fterm (g z : K) (p : Point cs g z) : val v_fterm g z=s_fterm g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fterm).symm
  simpa only [s_fterm,r_fterm,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,D28F.h_g g z p] using v

def r_fu1 : Form:=(prod lawC v_fterm (castP [0]))
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fu1 : check (poly cs) 1 1 r_fu1 v_fu1=true:=by decide
def s_fu1 (g z : K) : K:=((s_fterm g z)*0)
theorem h_fu1 (g z : K) (p : Point cs g z) : val v_fu1 g z=s_fu1 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fu1).symm
  simpa only [s_fu1,r_fu1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fterm g z p,int_val] using v

def r_fv1 : Form:=(together (castP [1]) (prod lawC v_fsum (castP [0])))
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fv1 : check (poly cs) 3 1 r_fv1 v_fv1=true:=by decide
def s_fv1 (g z : K) : K:=(1+((s_fsum g z)*0))
theorem h_fv1 (g z : K) (p : Point cs g z) : val v_fv1 g z=s_fv1 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fv1).symm
  simpa only [s_fv1,r_fv1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,h_fsum g z p] using v

def r_fu2 : Form:=(prod lawC v_fterm v_fv1)
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fu2 : check (poly cs) 709 1 r_fu2 v_fu2=true:=by decide
def s_fu2 (g z : K) : K:=((s_fterm g z)*(s_fv1 g z))
theorem h_fu2 (g z : K) (p : Point cs g z) : val v_fu2 g z=s_fu2 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fu2).symm
  simpa only [s_fu2,r_fu2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fterm g z p,h_fv1 g z p] using v

def r_fv2 : Form:=(together v_fu1 (prod lawC v_fsum v_fv1))
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fv2 : check (poly cs) 5 1 r_fv2 v_fv2=true:=by decide
def s_fv2 (g z : K) : K:=((s_fu1 g z)+((s_fsum g z)*(s_fv1 g z)))
theorem h_fv2 (g z : K) (p : Point cs g z) : val v_fv2 g z=s_fv2 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fv2).symm
  simpa only [s_fv2,r_fv2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fu1 g z p,h_fsum g z p,h_fv1 g z p] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28ZInterp
