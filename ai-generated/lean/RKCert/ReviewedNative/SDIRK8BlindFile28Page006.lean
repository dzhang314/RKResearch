module

public import RKCert.ReviewedNative.SDIRK8BlindFile28Page005

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_site0h : Form:=(prod lawC (minus (minus (minus (castP [1]) G) (prod lawC G (castP [0]))) G) BlindReads28.ivg)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_site0h : check (poly cs) 88 1 r_site0h v_site0h=true:=by decide
def s_site0h (g _z : K) : K:=((1-g-g*0-g)/g)
theorem h_site0h (g z : K) (p : Point cs g z) : val v_site0h g z=(((1-g-g*0-g)/g)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_site0h).symm
  have e : val v_site0h g z=((((1-g)-(g*0))-g)*(g⁻¹)) := by
    simpa only [r_site0h,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,BlindReads28.inv_true g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by simp [div_eq_mul_inv])

def r_site0u : Form:=(prod lawC (prod lawC (minus (minus (pw lawC v_site0h 2) (smul (2) v_site0h)) (castP [1])) (minus v_site0h v_hx)) (minus v_site0h v_hz))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_site0u : check (poly cs) 506 81 r_site0u v_site0u=true:=by decide
def s_site0u (g z : K) : K:=(BlindProducts.donorU g (val (X cs) g z) 0)
theorem h_site0u (g z : K) (p : Point cs g z) : val v_site0u g z=((BlindProducts.donorU g (val (X cs) g z) 0)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_site0u).symm
  have e : val v_site0u g z=(((((((1-g-g*0-g)/g)^2)-((2:K)*((1-g-g*0-g)/g)))-1)*(((1-g-g*0-g)/g)-(((val (X cs) g z)-g)/g)))*(((1-g-g*0-g)/g)-(((BlindProducts.zThree g (val (X cs) g z))-g)/g))) := by
    simpa only [r_site0u,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_site0h g z p,int_val,h_hx g z p,h_hz g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_fixedScale0 : Form:=(prod lawC v_site0u ri0)
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fixedScale0 : check (poly cs) 1038 27 r_fixedScale0 rfix0=true:=by decide
def s_fixedScale0 (g z : K) : K:=(BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) FiveCardinal.Site.zero)
theorem h_fixedScale0 (g z : K) (p : Point cs g z) : val rfix0 g z=((BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) FiveCardinal.Site.zero)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_fixedScale0).symm
  have e : val rfix0 g z=((BlindProducts.donorU g (val (X cs) g z) 0)*(val ri0 g z)) := by
    simpa only [r_fixedScale0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_site0u g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_site1h : Form:=(prod lawC (minus (minus (minus (castP [1]) G) (prod lawC G fixed1)) G) BlindReads28.ivg)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_site1h : check (poly cs) 263 28 r_site1h v_site1h=true:=by decide
def s_site1h (g z : K) : K:=((1-g-g*(BlindProducts.Xrear g (val (DonorChart.Y cs) g z))-g)/g)
theorem h_site1h (g z : K) (p : Point cs g z) : val v_site1h g z=(((1-g-g*(BlindProducts.Xrear g (val (DonorChart.Y cs) g z))-g)/g)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_site1h).symm
  have e : val v_site1h g z=((((1-g)-(g*(BlindProducts.Xrear g (val (DonorChart.Y cs) g z))))-g)*(g⁻¹)) := by
    simpa only [r_site1h,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,h_xr g z p,BlindReads28.inv_true g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by simp [div_eq_mul_inv])

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
