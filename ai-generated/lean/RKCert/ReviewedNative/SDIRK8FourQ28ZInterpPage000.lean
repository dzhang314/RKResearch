module

public import RKCert.ReviewedNative.SDIRK8FourQ28ZInterpData

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28ZInterp
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_fg2 : Form:=(pw lawC D28F.v_g 2)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fg2 : check (poly cs) 3 1 r_fg2 v_fg2=true:=by decide
def s_fg2 (g z : K) : K:=((Program.g (chart cs false g z))^2)
theorem h_fg2 (g z : K) (p : Point cs g z) : val v_fg2 g z=s_fg2 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fg2).symm
  simpa only [s_fg2,r_fg2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,D28F.h_g g z p] using v

def r_fsite0 : Form:=(together D28F.v_g (castP [0]))
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fsite0 : check (poly cs) 3 1 r_fsite0 v_fsite0=true:=by decide
def s_fsite0 (g z : K) : K:=((Program.g (chart cs false g z))+0)
theorem h_fsite0 (g z : K) (p : Point cs g z) : val v_fsite0 g z=s_fsite0 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fsite0).symm
  simpa only [s_fsite0,r_fsite0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,D28F.h_g g z p,int_val] using v

def r_fp0_1 : Form:=(prod lawC (castP [1]) v_fsite0)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fp0_1 : check (poly cs) 3 1 r_fp0_1 v_fp0_1=true:=by decide
def s_fp0_1 (g z : K) : K:=(1*(s_fsite0 g z))
theorem h_fp0_1 (g z : K) (p : Point cs g z) : val v_fp0_1 g z=s_fp0_1 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fp0_1).symm
  simpa only [s_fp0_1,r_fp0_1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,h_fsite0 g z p] using v

def r_fp0_2 : Form:=(prod lawC v_fp0_1 v_fsite0)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fp0_2 : check (poly cs) 3 1 r_fp0_2 v_fp0_2=true:=by decide
def s_fp0_2 (g z : K) : K:=((s_fp0_1 g z)*(s_fsite0 g z))
theorem h_fp0_2 (g z : K) (p : Point cs g z) : val v_fp0_2 g z=s_fp0_2 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fp0_2).symm
  simpa only [s_fp0_2,r_fp0_2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fp0_1 g z p,h_fsite0 g z p] using v

def r_fp0_3 : Form:=(prod lawC v_fp0_2 v_fsite0)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fp0_3 : check (poly cs) 3 1 r_fp0_3 v_fp0_3=true:=by decide
def s_fp0_3 (g z : K) : K:=((s_fp0_2 g z)*(s_fsite0 g z))
theorem h_fp0_3 (g z : K) (p : Point cs g z) : val v_fp0_3 g z=s_fp0_3 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fp0_3).symm
  simpa only [s_fp0_3,r_fp0_3,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fp0_2 g z p,h_fsite0 g z p] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28ZInterp
