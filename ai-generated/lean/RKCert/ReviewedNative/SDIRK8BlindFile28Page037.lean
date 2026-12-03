module

public import RKCert.ReviewedNative.SDIRK8BlindFile28Page036

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_grid6h : Form:=(prod lawC (minus (minus (minus (castP [1]) G) (prod lawC G (castP [6]))) G) BlindReads28.ivg)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_grid6h : check (poly cs) 90 1 r_grid6h v_grid6h=true:=by decide
def s_grid6h (g _z : K) : K:=((1-g-g*6-g)/g)
theorem h_grid6h (g z : K) (p : Point cs g z) : val v_grid6h g z=(((1-g-g*6-g)/g)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_grid6h).symm
  have e : val v_grid6h g z=((((1-g)-(g*6))-g)*(g⁻¹)) := by
    simpa only [r_grid6h,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,BlindReads28.inv_true g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by simp [div_eq_mul_inv])

def r_grid6u : Form:=(prod lawC (prod lawC (minus (minus (pw lawC v_grid6h 2) (smul (2) v_grid6h)) (castP [1])) (minus v_grid6h v_hx)) (minus v_grid6h v_hz))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_grid6u : check (poly cs) 506 81 r_grid6u v_grid6u=true:=by decide
def s_grid6u (g z : K) : K:=(BlindProducts.donorU g (val (X cs) g z) 6)
theorem h_grid6u (g z : K) (p : Point cs g z) : val v_grid6u g z=((BlindProducts.donorU g (val (X cs) g z) 6)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_grid6u).symm
  have e : val v_grid6u g z=(((((((1-g-g*6-g)/g)^2)-((2:K)*((1-g-g*6-g)/g)))-1)*(((1-g-g*6-g)/g)-(((val (X cs) g z)-g)/g)))*(((1-g-g*6-g)/g)-(((BlindProducts.zThree g (val (X cs) g z))-g)/g))) := by
    simpa only [r_grid6u,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_grid6h g z p,int_val,h_hx g z p,h_hz g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_n6Wfix0 : Form:=(minus (minus v_W0b2 (prod lawC (minus (castP [2]) (castP [6])) v_W0b1)) (prod lawC (castP [6]) (minus v_W0b1 (prod lawC (minus (castP [2]) (castP [6])) v_W0b0))))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_n6Wfix0 : check (poly cs) 315 1 r_n6Wfix0 v_n6Wfix0=true:=by decide
def s_n6Wfix0 (g z : K) : K:=(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 6 (2-6) FiveCardinal.Site.zero)
theorem h_n6Wfix0 (g z : K) (p : Point cs g z) : val v_n6Wfix0 g z=((FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 6 (2-6) FiveCardinal.Site.zero)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_n6Wfix0).symm
  have e : val v_n6Wfix0 g z=(((BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.zero 2)-((2-6)*(BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.zero 1)))-(6*((BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.zero 1)-((2-6)*(BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.zero 0))))) := by
    simpa only [r_n6Wfix0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_W0b2 g z p,int_val,h_W0b1 g z p,h_W0b0 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_n6Wfix1 : Form:=(minus (minus v_W1b2 (prod lawC (minus (castP [2]) (castP [6])) v_W1b1)) (prod lawC (castP [6]) (minus v_W1b1 (prod lawC (minus (castP [2]) (castP [6])) v_W1b0))))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_n6Wfix1 : check (poly cs) 316 1 r_n6Wfix1 v_n6Wfix1=true:=by decide
def s_n6Wfix1 (g z : K) : K:=(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 6 (2-6) FiveCardinal.Site.first)
theorem h_n6Wfix1 (g z : K) (p : Point cs g z) : val v_n6Wfix1 g z=((FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 6 (2-6) FiveCardinal.Site.first)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_n6Wfix1).symm
  have e : val v_n6Wfix1 g z=(((BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.first 2)-((2-6)*(BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.first 1)))-(6*((BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.first 1)-((2-6)*(BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.first 0))))) := by
    simpa only [r_n6Wfix1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_W1b2 g z p,int_val,h_W1b1 g z p,h_W1b0 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
