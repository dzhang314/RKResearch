module

public import RKCert.ReviewedNative.SDIRK8BlindReads28Page012

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_ip3 : Form:=(prod lawC v_ip2 ivg)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_ip3 : check (poly cs) 185 27 r_ip3 v_ip3=true:=by decide
def s_ip3 (g _z : K) : K:=((g⁻¹)^3)
theorem h_ip3 (g z : K) (p : Point cs g z) : val v_ip3 g z=(((g⁻¹)^3)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_ip3).symm
  have e : val v_ip3 g z=(((g⁻¹)^2)*(g⁻¹)) := by
    simpa only [r_ip3,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_ip2 g z p,inv_true g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by ring)

def r_ip4 : Form:=(prod lawC v_ip3 ivg)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_ip4 : check (poly cs) 199 27 r_ip4 v_ip4=true:=by decide
def s_ip4 (g _z : K) : K:=((g⁻¹)^4)
theorem h_ip4 (g z : K) (p : Point cs g z) : val v_ip4 g z=(((g⁻¹)^4)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_ip4).symm
  have e : val v_ip4 g z=(((g⁻¹)^3)*(g⁻¹)) := by
    simpa only [r_ip4,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_ip3 g z p,inv_true g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by ring)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
