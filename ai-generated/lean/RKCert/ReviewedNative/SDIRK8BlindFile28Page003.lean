module

public import RKCert.ReviewedNative.SDIRK8BlindFile28Page002

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_cread1 : Form:=(prod lawC (smul (-1) (minus (together BlindReads28.sample_v1 (smul (2) BlindReads28.sample_v2)) BlindReads28.sample_v3)) (atom 1 [1] []))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_cread1 : check (poly cs) 322 1 r_cread1 cross1=true:=by decide
def s_cread1 (g z : K) : K:=(BlindProducts.Cread g (val (X cs) g z) 1)
theorem h_cread1 (g z : K) (p : Point cs g z) : val cross1 g z=((BlindProducts.Cread g (val (X cs) g z) 1)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_cread1).symm
  have e : val cross1 g z=(((-1:K)*(((BlindProducts.VR g (val (X cs) g z) 1)+((2:K)*(BlindProducts.VR g (val (X cs) g z) 2)))-(BlindProducts.VR g (val (X cs) g z) 3)))*(1/2)) := by
    simpa only [r_cread1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,BlindReads28.h_mask1 g z p,BlindReads28.h_mask2 g z p,BlindReads28.h_mask3 g z p,exact_frac 1 g z,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by simp only [BlindProducts.Cread,div_eq_mul_inv]; ring)

def r_crossCharge1 : Form:=(together (prod lawC fixed1 eps0) (prod lawC fixed2 eps1))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_crossCharge1 : check (poly cs) 406 27 r_crossCharge1 cross1=true:=by decide
def s_crossCharge1 (g z : K) : K:=(((BlindProducts.Xrear g (val (DonorChart.Y cs) g z))*(val eps0 g z))+((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))*(val eps1 g z)))
theorem h_crossCharge1 (g z : K) (p : Point cs g z) : val cross1 g z=s_crossCharge1 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_crossCharge1).symm
  simpa only [s_crossCharge1,r_crossCharge1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_xr g z p,h_zr g z p] using v

def r_scaleCharge1 : Form:=(prod lawC ratio2 rho1)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_scaleCharge1 : check (poly cs) 444 27 r_scaleCharge1 eps1=true:=by decide
def s_scaleCharge1 (g z : K) : K:=((val ratio2 g z)*(val rho1 g z))
theorem h_scaleCharge1 (g z : K) (p : Point cs g z) : val eps1 g z=s_scaleCharge1 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_scaleCharge1).symm
  simpa only [s_scaleCharge1,r_scaleCharge1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero] using v

def r_unitRatio0 : Form:=(prod lawC ratio0 ri0)
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_unitRatio0 : check (poly cs) 874 27 r_unitRatio0 (castP [1])=true:=by decide
def s_unitRatio0 (g z : K) : K:=((val ratio0 g z)*(val ri0 g z))
theorem h_unitRatio0 (g z : K) (p : Point cs g z) : val (castP [1]) g z=s_unitRatio0 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_unitRatio0).symm
  simpa only [s_unitRatio0,r_unitRatio0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero] using v

theorem e_unitRatio0 (g z : K) (p : Point cs g z) : ((val ratio0 g z)*(val ri0 g z))=1 :=
  (h_unitRatio0 g z p).symm.trans (one_atom g z)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
