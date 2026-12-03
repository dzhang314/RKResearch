module

public import RKCert.ReviewedNative.SDIRK8BlindReads28Page017

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_mask1 : Form:=(prod lawC (smul (-1) ivg) (together (together (prod lawC v_ip4 v_M21) (smul (2) (smul (-1) (prod lawC v_ip3 v_M11)))) (smul (-1) (prod lawC v_ip2 v_M01))))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_mask1 : check (poly cs) 395 54 r_mask1 sample_v1=true:=by decide
def s_mask1 (g z : K) : K:=(BlindProducts.VR g (val (X cs) g z) 1)
theorem h_mask1 (g z : K) (p : Point cs g z) : val sample_v1 g z=((BlindProducts.VR g (val (X cs) g z) 1)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_mask1).symm
  have e : val sample_v1 g z=(((-1:K)*(g⁻¹))*(((((g⁻¹)^4)*(BlindProducts.Models.fM21 g (val (X cs) g z)))+((2:K)*((-1:K)*(((g⁻¹)^3)*(BlindProducts.Models.fM11 g (val (X cs) g z))))))+((-1:K)*(((g⁻¹)^2)*(BlindProducts.Models.fM01 g (val (X cs) g z)))))) := by
    simpa only [r_mask1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,inv_true g z p,h_ip4 g z p,h_M21 g z p,h_ip3 g z p,h_M11 g z p,h_ip2 g z p,h_M01 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by simp only [BlindProducts.VR,BlindProducts.Vread,BlindProducts.Vterm,BlindProducts.Models.eqM01,BlindProducts.Models.eqM11,BlindProducts.Models.eqM21]; ring)

def r_mask2 : Form:=(prod lawC v_ip2 (together (together (prod lawC v_ip4 v_M22) (smul (2) (smul (-1) (prod lawC v_ip3 v_M12)))) (smul (-1) (prod lawC v_ip2 v_M02))))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_mask2 : check (poly cs) 418 54 r_mask2 sample_v2=true:=by decide
def s_mask2 (g z : K) : K:=(BlindProducts.VR g (val (X cs) g z) 2)
theorem h_mask2 (g z : K) (p : Point cs g z) : val sample_v2 g z=((BlindProducts.VR g (val (X cs) g z) 2)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_mask2).symm
  have e : val sample_v2 g z=(((g⁻¹)^2)*(((((g⁻¹)^4)*(BlindProducts.Models.fM22 g (val (X cs) g z)))+((2:K)*((-1:K)*(((g⁻¹)^3)*(BlindProducts.Models.fM12 g (val (X cs) g z))))))+((-1:K)*(((g⁻¹)^2)*(BlindProducts.Models.fM02 g (val (X cs) g z)))))) := by
    simpa only [r_mask2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_ip2 g z p,h_ip4 g z p,h_M22 g z p,h_ip3 g z p,h_M12 g z p,h_M02 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by simp only [BlindProducts.VR,BlindProducts.Vread,BlindProducts.Vterm,BlindProducts.Models.eqM02,BlindProducts.Models.eqM12,BlindProducts.Models.eqM22]; ring)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
