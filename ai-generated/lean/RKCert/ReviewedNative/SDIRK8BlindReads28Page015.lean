module

public import RKCert.ReviewedNative.SDIRK8BlindReads28Page014

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_m2 : Form:=(prod lawC D28R.v_m2 v_ip2)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_m2 : check (poly cs) 267 27 r_m2 sample_m2=true:=by decide
def s_m2 (g z : K) : K:=(BlindProducts.Wread g (val (X cs) g z) 2)
theorem h_m2 (g z : K) (p : Point cs g z) : val sample_m2 g z=((BlindProducts.Wread g (val (X cs) g z) 2)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_m2).symm
  have e : val sample_m2 g z=((Program.m2 (chart cs true g z))*((g⁻¹)^2)) := by
    simpa only [r_m2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,D28R.h_m2 g z p,h_ip2 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by change (Program.m2 (chart cs true g z))*_=Program.m2 (chart cs true g z)/g^2; simp [div_eq_mul_inv])

def r_m3 : Form:=(prod lawC D28R.v_m3 v_ip3)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_m3 : check (poly cs) 279 27 r_m3 sample_m3=true:=by decide
def s_m3 (g z : K) : K:=(BlindProducts.Wread g (val (X cs) g z) 3)
theorem h_m3 (g z : K) (p : Point cs g z) : val sample_m3 g z=((BlindProducts.Wread g (val (X cs) g z) 3)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_m3).symm
  have e : val sample_m3 g z=((Program.m3 (chart cs true g z))*((g⁻¹)^3)) := by
    simpa only [r_m3,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,D28R.h_m3 g z p,h_ip3 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by change (Program.m3 (chart cs true g z))*_=Program.m3 (chart cs true g z)/g^3; simp [div_eq_mul_inv])

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
