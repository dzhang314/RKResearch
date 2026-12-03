module

public import RKCert.ReviewedNative.SDIRK8BlindFile28Page001

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_cread0 : Form:=(prod lawC (smul (-1) (minus (together BlindReads28.sample_v0 (smul (2) BlindReads28.sample_v1)) BlindReads28.sample_v2)) (atom 1 [1] []))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_cread0 : check (poly cs) 306 1 r_cread0 cross0=true:=by decide
def s_cread0 (g z : K) : K:=(BlindProducts.Cread g (val (X cs) g z) 0)
theorem h_cread0 (g z : K) (p : Point cs g z) : val cross0 g z=((BlindProducts.Cread g (val (X cs) g z) 0)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_cread0).symm
  have e : val cross0 g z=(((-1:K)*(((BlindProducts.VR g (val (X cs) g z) 0)+((2:K)*(BlindProducts.VR g (val (X cs) g z) 1)))-(BlindProducts.VR g (val (X cs) g z) 2)))*(1/2)) := by
    simpa only [r_cread0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,BlindReads28.h_mask0 g z p,BlindReads28.h_mask1 g z p,BlindReads28.h_mask2 g z p,exact_frac 1 g z,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by simp only [BlindProducts.Cread,div_eq_mul_inv]; ring)

def r_crossCharge0 : Form:=(together eps0 eps1)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_crossCharge0 : check (poly cs) 262 1 r_crossCharge0 cross0=true:=by decide
def s_crossCharge0 (g z : K) : K:=((val eps0 g z)+(val eps1 g z))
theorem h_crossCharge0 (g z : K) (p : Point cs g z) : val cross0 g z=s_crossCharge0 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_crossCharge0).symm
  simpa only [s_crossCharge0,r_crossCharge0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero] using v

def r_scaleCharge0 : Form:=(prod lawC ratio1 rho0)
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_scaleCharge0 : check (poly cs) 556 27 r_scaleCharge0 eps0=true:=by decide
def s_scaleCharge0 (g z : K) : K:=((val ratio1 g z)*(val rho0 g z))
theorem h_scaleCharge0 (g z : K) (p : Point cs g z) : val eps0 g z=s_scaleCharge0 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_scaleCharge0).symm
  simpa only [s_scaleCharge0,r_scaleCharge0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero] using v

def r_charge1 : Form:=(together (prod lawC fixed1 rho0) (prod lawC fixed2 rho1))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_charge1 : check (poly cs) 340 27 r_charge1 BlindReads28.sample_y1=true:=by decide
def s_charge1 (g z : K) : K:=(((BlindProducts.Xrear g (val (DonorChart.Y cs) g z))*(val rho0 g z))+((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))*(val rho1 g z)))
theorem h_charge1 (g z : K) (p : Point cs g z) : val BlindReads28.sample_y1 g z=s_charge1 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_charge1).symm
  simpa only [s_charge1,r_charge1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_xr g z p,h_zr g z p] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
