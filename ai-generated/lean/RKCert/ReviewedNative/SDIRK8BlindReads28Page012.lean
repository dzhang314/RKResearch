module

public import RKCert.ReviewedNative.SDIRK8BlindReads28Page011

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

theorem inv_true (g z : K) (p : Point cs g z) : val ivg g z=g⁻¹ := by
  have h : g*val ivg g z=1:=(h_inverseUnit g z p).symm.trans (one_atom g z)
  apply mul_left_cancel₀ (unit_of_prod h)
  rw [h,mul_inv_cancel₀ (unit_of_prod h)]

def r_ip2 : Form:=(prod lawC ivg ivg)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_ip2 : check (poly cs) 170 27 r_ip2 v_ip2=true:=by decide
def s_ip2 (g _z : K) : K:=((g⁻¹)^2)
theorem h_ip2 (g z : K) (p : Point cs g z) : val v_ip2 g z=(((g⁻¹)^2)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_ip2).symm
  have e : val v_ip2 g z=((g⁻¹)*(g⁻¹)) := by
    simpa only [r_ip2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,inv_true g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by ring)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
