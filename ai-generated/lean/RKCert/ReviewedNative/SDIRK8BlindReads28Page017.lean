module

public import RKCert.ReviewedNative.SDIRK8BlindReads28Page016

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_y1 : Form:=(prod lawC D28R.v_y1 v_ip3)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_y1 : check (poly cs) 277 27 r_y1 sample_y1=true:=by decide
def s_y1 (g z : K) : K:=(BlindProducts.Yr1 g (val (X cs) g z))
theorem h_y1 (g z : K) (p : Point cs g z) : val sample_y1 g z=((BlindProducts.Yr1 g (val (X cs) g z))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_y1).symm
  have e : val sample_y1 g z=((Program.y1 (chart cs true g z))*((g⁻¹)^3)) := by
    simpa only [r_y1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,D28R.h_y1 g z p,h_ip3 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by change (Program.y1 (chart cs true g z))*_=Program.y1 (chart cs true g z)/g^3; simp [div_eq_mul_inv])

def r_mask0 : Form:=(prod lawC (castP [1]) (together (together (prod lawC v_ip4 v_M20) (smul (2) (smul (-1) (prod lawC v_ip3 v_M10)))) (smul (-1) (prod lawC v_ip2 v_M00))))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_mask0 : check (poly cs) 316 27 r_mask0 sample_v0=true:=by decide
def s_mask0 (g z : K) : K:=(BlindProducts.VR g (val (X cs) g z) 0)
theorem h_mask0 (g z : K) (p : Point cs g z) : val sample_v0 g z=((BlindProducts.VR g (val (X cs) g z) 0)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_mask0).symm
  have e : val sample_v0 g z=(1*(((((g⁻¹)^4)*(BlindProducts.Models.fM20 g (val (X cs) g z)))+((2:K)*((-1:K)*(((g⁻¹)^3)*(BlindProducts.Models.fM10 g (val (X cs) g z))))))+((-1:K)*(((g⁻¹)^2)*(BlindProducts.Models.fM00 g (val (X cs) g z)))))) := by
    simpa only [r_mask0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,h_ip4 g z p,h_M20 g z p,h_ip3 g z p,h_M10 g z p,h_ip2 g z p,h_M00 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by simp only [BlindProducts.VR,BlindProducts.Vread,BlindProducts.Vterm,BlindProducts.Models.eqM00,BlindProducts.Models.eqM10,BlindProducts.Models.eqM20]; ring)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
