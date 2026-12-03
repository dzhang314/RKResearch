module

public import RKCert.ReviewedNative.SDIRK8BlindReads28Page015

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_m4 : Form:=(prod lawC D28R.v_m4 v_ip4)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_m4 : check (poly cs) 287 27 r_m4 sample_m4=true:=by decide
def s_m4 (g z : K) : K:=(BlindProducts.Wread g (val (X cs) g z) 4)
theorem h_m4 (g z : K) (p : Point cs g z) : val sample_m4 g z=((BlindProducts.Wread g (val (X cs) g z) 4)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_m4).symm
  have e : val sample_m4 g z=((Program.m4 (chart cs true g z))*((g⁻¹)^4)) := by
    simpa only [r_m4,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,D28R.h_m4 g z p,h_ip4 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by change (Program.m4 (chart cs true g z))*_=Program.m4 (chart cs true g z)/g^4; simp [div_eq_mul_inv])

def r_y0 : Form:=(prod lawC D28R.v_y0 v_ip2)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_y0 : check (poly cs) 265 27 r_y0 sample_y0=true:=by decide
def s_y0 (g z : K) : K:=(BlindProducts.Yr0 g (val (X cs) g z))
theorem h_y0 (g z : K) (p : Point cs g z) : val sample_y0 g z=((BlindProducts.Yr0 g (val (X cs) g z))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_y0).symm
  have e : val sample_y0 g z=((Program.y0 (chart cs true g z))*((g⁻¹)^2)) := by
    simpa only [r_y0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,D28R.h_y0 g z p,h_ip2 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by change (Program.y0 (chart cs true g z))*_=Program.y0 (chart cs true g z)/g^2; simp [div_eq_mul_inv])

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
