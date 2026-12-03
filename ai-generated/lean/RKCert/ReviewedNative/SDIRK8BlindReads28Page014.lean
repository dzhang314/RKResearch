module

public import RKCert.ReviewedNative.SDIRK8BlindReads28Page013

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_m0 : Form:=(prod lawC D28R.v_m0 (castP [1]))
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_m0 : check (poly cs) 178 1 r_m0 sample_m0=true:=by decide
def s_m0 (g z : K) : K:=(BlindProducts.Wread g (val (X cs) g z) 0)
theorem h_m0 (g z : K) (p : Point cs g z) : val sample_m0 g z=((BlindProducts.Wread g (val (X cs) g z) 0)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_m0).symm
  have e : val sample_m0 g z=((Program.m0 (chart cs true g z))*1) := by
    simpa only [r_m0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,D28R.h_m0 g z p,int_val,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by change (Program.m0 (chart cs true g z))*_=Program.m0 (chart cs true g z)/g^0; simp [div_eq_mul_inv])

def r_m1 : Form:=(prod lawC D28R.v_m1 ivg)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_m1 : check (poly cs) 248 27 r_m1 sample_m1=true:=by decide
def s_m1 (g z : K) : K:=(BlindProducts.Wread g (val (X cs) g z) 1)
theorem h_m1 (g z : K) (p : Point cs g z) : val sample_m1 g z=((BlindProducts.Wread g (val (X cs) g z) 1)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_m1).symm
  have e : val sample_m1 g z=((Program.m1 (chart cs true g z))*(g⁻¹)) := by
    simpa only [r_m1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,D28R.h_m1 g z p,inv_true g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by change (Program.m1 (chart cs true g z))*_=Program.m1 (chart cs true g z)/g^1; simp [div_eq_mul_inv])

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
