module

public import RKCert.ReviewedNative.SDIRK8BlindReads28Page018

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_mask3 : Form:=(prod lawC (smul (-1) v_ip3) (together (together (prod lawC v_ip4 v_M23) (smul (2) (smul (-1) (prod lawC v_ip3 v_M13)))) (smul (-1) (prod lawC v_ip2 v_M03))))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_mask3 : check (poly cs) 431 54 r_mask3 sample_v3=true:=by decide
def s_mask3 (g z : K) : K:=(BlindProducts.VR g (val (X cs) g z) 3)
theorem h_mask3 (g z : K) (p : Point cs g z) : val sample_v3 g z=((BlindProducts.VR g (val (X cs) g z) 3)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_mask3).symm
  have e : val sample_v3 g z=(((-1:K)*((g⁻¹)^3))*(((((g⁻¹)^4)*(BlindProducts.Models.fM23 g (val (X cs) g z)))+((2:K)*((-1:K)*(((g⁻¹)^3)*(BlindProducts.Models.fM13 g (val (X cs) g z))))))+((-1:K)*(((g⁻¹)^2)*(BlindProducts.Models.fM03 g (val (X cs) g z)))))) := by
    simpa only [r_mask3,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_ip3 g z p,h_ip4 g z p,h_M23 g z p,h_M13 g z p,h_ip2 g z p,h_M03 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by simp only [BlindProducts.VR,BlindProducts.Vread,BlindProducts.Vterm,BlindProducts.Models.eqM03,BlindProducts.Models.eqM13,BlindProducts.Models.eqM23]; ring)

def r_mask4 : Form:=(prod lawC v_ip4 (together (together (prod lawC v_ip4 v_M24) (smul (2) (smul (-1) (prod lawC v_ip3 v_M14)))) (smul (-1) (prod lawC v_ip2 v_M04))))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_mask4 : check (poly cs) 447 54 r_mask4 sample_v4=true:=by decide
def s_mask4 (g z : K) : K:=(BlindProducts.VR g (val (X cs) g z) 4)
theorem h_mask4 (g z : K) (p : Point cs g z) : val sample_v4 g z=((BlindProducts.VR g (val (X cs) g z) 4)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_mask4).symm
  have e : val sample_v4 g z=(((g⁻¹)^4)*(((((g⁻¹)^4)*(BlindProducts.Models.fM24 g (val (X cs) g z)))+((2:K)*((-1:K)*(((g⁻¹)^3)*(BlindProducts.Models.fM14 g (val (X cs) g z))))))+((-1:K)*(((g⁻¹)^2)*(BlindProducts.Models.fM04 g (val (X cs) g z)))))) := by
    simpa only [r_mask4,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_ip4 g z p,h_M24 g z p,h_ip3 g z p,h_M14 g z p,h_ip2 g z p,h_M04 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by simp only [BlindProducts.VR,BlindProducts.Vread,BlindProducts.Vterm,BlindProducts.Models.eqM04,BlindProducts.Models.eqM14,BlindProducts.Models.eqM24]; ring)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
