module

public import RKCert.ReviewedNative.SDIRK8BlindFile28Page004

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_den2 : Form:=(prod lawC di2 (prod lawC (minus fixed2 (castP [0])) (prod lawC (minus fixed2 fixed1) (castP [1]))))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_den2 : check (poly cs) 489 54 r_den2 (castP [1])=true:=by decide
def s_den2 (g z : K) : K:=(val di2 g z)*FiveCardinal.Fi (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.second (FiveCardinal.label (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.second)
theorem h_den2 (g z : K) (p : Point cs g z) : val (castP [1]) g z=((val di2 g z)*FiveCardinal.Fi (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.second (FiveCardinal.label (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.second)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_den2).symm
  have e : val (castP [1]) g z=((val di2 g z)*(((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))-0)*(((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))-(BlindProducts.Xrear g (val (DonorChart.Y cs) g z)))*1))) := by
    simpa only [r_den2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_zr g z p,int_val,h_xr g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

theorem e_den2 (g z : K) (p : Point cs g z) : (val di2 g z)*FiveCardinal.Fi (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.second (FiveCardinal.label (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.second)=1 :=
  (h_den2 g z p).symm.trans (one_atom g z)

def r_third : Form:=(prod lawC (minus (prod lawC (castP [3]) (X cs)) G) (atom 1 [1] []))
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_third : check (poly cs) 183 1 r_third v_third=true:=by decide
def s_third (g z : K) : K:=(BlindProducts.zThree g (val (X cs) g z))
theorem h_third (g z : K) (p : Point cs g z) : val v_third g z=((BlindProducts.zThree g (val (X cs) g z))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_third).symm
  have e : val v_third g z=(((3*(val (X cs) g z))-g)*(1/2)) := by
    simpa only [r_third,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,exact_frac 1 g z,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by simp [BlindProducts.zThree,div_eq_mul_inv])

def r_hx : Form:=(prod lawC (minus (X cs) G) BlindReads28.ivg)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_hx : check (poly cs) 260 27 r_hx v_hx=true:=by decide
def s_hx (g z : K) : K:=(((val (X cs) g z)-g)/g)
theorem h_hx (g z : K) (p : Point cs g z) : val v_hx g z=((((val (X cs) g z)-g)/g)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_hx).symm
  have e : val v_hx g z=(((val (X cs) g z)-g)*(g⁻¹)) := by
    simpa only [r_hx,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,g_val g z,BlindReads28.inv_true g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by simp [div_eq_mul_inv])

def r_hz : Form:=(prod lawC (minus v_third G) BlindReads28.ivg)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_hz : check (poly cs) 258 27 r_hz v_hz=true:=by decide
def s_hz (g z : K) : K:=(((BlindProducts.zThree g (val (X cs) g z))-g)/g)
theorem h_hz (g z : K) (p : Point cs g z) : val v_hz g z=((((BlindProducts.zThree g (val (X cs) g z))-g)/g)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_hz).symm
  have e : val v_hz g z=(((BlindProducts.zThree g (val (X cs) g z))-g)*(g⁻¹)) := by
    simpa only [r_hz,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_third g z p,g_val g z,BlindReads28.inv_true g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by simp [div_eq_mul_inv])

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
