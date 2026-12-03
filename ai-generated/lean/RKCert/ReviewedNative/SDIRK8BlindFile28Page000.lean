module

public import RKCert.ReviewedNative.SDIRK8BlindFile28Data

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_xr : Form:=(prod lawC (minus (minus (castP [1]) G) (DonorChart.Y cs)) BlindReads28.ivg)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_xr : check (poly cs) 260 27 r_xr fixed1=true:=by decide
def s_xr (g z : K) : K:=(BlindProducts.Xrear g (val (DonorChart.Y cs) g z))
theorem h_xr (g z : K) (p : Point cs g z) : val fixed1 g z=((BlindProducts.Xrear g (val (DonorChart.Y cs) g z))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_xr).symm
  have e : val fixed1 g z=(((1-g)-(val (DonorChart.Y cs) g z))*(g⁻¹)) := by
    simpa only [r_xr,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,BlindReads28.inv_true g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by simp [BlindProducts.Xrear,div_eq_mul_inv])

def r_zr : Form:=(prod lawC (smul (3) fixed1) (atom 1 [1] []))
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_zr : check (poly cs) 180 1 r_zr fixed2=true:=by decide
def s_zr (g z : K) : K:=(BlindProducts.Zrear g (val (DonorChart.Y cs) g z))
theorem h_zr (g z : K) (p : Point cs g z) : val fixed2 g z=((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_zr).symm
  have e : val fixed2 g z=(((3:K)*(BlindProducts.Xrear g (val (DonorChart.Y cs) g z)))*(1/2)) := by
    simpa only [r_zr,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_xr g z p,exact_frac 1 g z,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by simp [BlindProducts.Zrear,div_eq_mul_inv])

def r_xunit : Form:=(prod lawC fixed1 iu1)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_xunit : check (poly cs) 296 27 r_xunit (castP [1])=true:=by decide
def s_xunit (g z : K) : K:=((BlindProducts.Xrear g (val (DonorChart.Y cs) g z))*(val iu1 g z))
theorem h_xunit (g z : K) (p : Point cs g z) : val (castP [1]) g z=s_xunit g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_xunit).symm
  simpa only [s_xunit,r_xunit,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_xr g z p] using v

theorem e_xunit (g z : K) (p : Point cs g z) : ((BlindProducts.Xrear g (val (DonorChart.Y cs) g z))*(val iu1 g z))=1 :=
  (h_xunit g z p).symm.trans (one_atom g z)

def r_zunit : Form:=(prod lawC fixed2 iu2)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_zunit : check (poly cs) 296 27 r_zunit (castP [1])=true:=by decide
def s_zunit (g z : K) : K:=((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))*(val iu2 g z))
theorem h_zunit (g z : K) (p : Point cs g z) : val (castP [1]) g z=s_zunit g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_zunit).symm
  simpa only [s_zunit,r_zunit,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_zr g z p] using v

theorem e_zunit (g z : K) (p : Point cs g z) : ((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))*(val iu2 g z))=1 :=
  (h_zunit g z p).symm.trans (one_atom g z)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
