module

public import RKCert.ReviewedNative.SDIRK8BlindFile28Page006

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_site1u : Form:=(prod lawC (prod lawC (minus (minus (pw lawC v_site1h 2) (smul (2) v_site1h)) (castP [1])) (minus v_site1h v_hx)) (minus v_site1h v_hz))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_site1u : check (poly cs) 749 81 r_site1u v_site1u=true:=by decide
def s_site1u (g z : K) : K:=(BlindProducts.donorU g (val (X cs) g z) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)))
theorem h_site1u (g z : K) (p : Point cs g z) : val v_site1u g z=((BlindProducts.donorU g (val (X cs) g z) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_site1u).symm
  have e : val v_site1u g z=(((((((1-g-g*(BlindProducts.Xrear g (val (DonorChart.Y cs) g z))-g)/g)^2)-((2:K)*((1-g-g*(BlindProducts.Xrear g (val (DonorChart.Y cs) g z))-g)/g)))-1)*(((1-g-g*(BlindProducts.Xrear g (val (DonorChart.Y cs) g z))-g)/g)-(((val (X cs) g z)-g)/g)))*(((1-g-g*(BlindProducts.Xrear g (val (DonorChart.Y cs) g z))-g)/g)-(((BlindProducts.zThree g (val (X cs) g z))-g)/g))) := by
    simpa only [r_site1u,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_site1h g z p,int_val,h_hx g z p,h_hz g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_fixedScale1 : Form:=(prod lawC v_site1u ri1)
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fixedScale1 : check (poly cs) 831 27 r_fixedScale1 rfix1=true:=by decide
def s_fixedScale1 (g z : K) : K:=(BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) FiveCardinal.Site.first)
theorem h_fixedScale1 (g z : K) (p : Point cs g z) : val rfix1 g z=((BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) FiveCardinal.Site.first)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_fixedScale1).symm
  have e : val rfix1 g z=((BlindProducts.donorU g (val (X cs) g z) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)))*(val ri1 g z)) := by
    simpa only [r_fixedScale1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_site1u g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_site2h : Form:=(prod lawC (minus (minus (minus (castP [1]) G) (prod lawC G fixed2)) G) BlindReads28.ivg)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_site2h : check (poly cs) 261 28 r_site2h v_site2h=true:=by decide
def s_site2h (g z : K) : K:=((1-g-g*(BlindProducts.Zrear g (val (DonorChart.Y cs) g z))-g)/g)
theorem h_site2h (g z : K) (p : Point cs g z) : val v_site2h g z=(((1-g-g*(BlindProducts.Zrear g (val (DonorChart.Y cs) g z))-g)/g)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_site2h).symm
  have e : val v_site2h g z=((((1-g)-(g*(BlindProducts.Zrear g (val (DonorChart.Y cs) g z))))-g)*(g⁻¹)) := by
    simpa only [r_site2h,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,h_zr g z p,BlindReads28.inv_true g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by simp [div_eq_mul_inv])

def r_site2u : Form:=(prod lawC (prod lawC (minus (minus (pw lawC v_site2h 2) (smul (2) v_site2h)) (castP [1])) (minus v_site2h v_hx)) (minus v_site2h v_hz))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_site2u : check (poly cs) 742 81 r_site2u v_site2u=true:=by decide
def s_site2u (g z : K) : K:=(BlindProducts.donorU g (val (X cs) g z) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)))
theorem h_site2u (g z : K) (p : Point cs g z) : val v_site2u g z=((BlindProducts.donorU g (val (X cs) g z) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_site2u).symm
  have e : val v_site2u g z=(((((((1-g-g*(BlindProducts.Zrear g (val (DonorChart.Y cs) g z))-g)/g)^2)-((2:K)*((1-g-g*(BlindProducts.Zrear g (val (DonorChart.Y cs) g z))-g)/g)))-1)*(((1-g-g*(BlindProducts.Zrear g (val (DonorChart.Y cs) g z))-g)/g)-(((val (X cs) g z)-g)/g)))*(((1-g-g*(BlindProducts.Zrear g (val (DonorChart.Y cs) g z))-g)/g)-(((BlindProducts.zThree g (val (X cs) g z))-g)/g))) := by
    simpa only [r_site2u,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_site2h g z p,int_val,h_hx g z p,h_hz g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
