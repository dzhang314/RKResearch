module

public import RKCert.ReviewedNative.SDIRK8BlindFile28Page029

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_grid4h : Form:=(prod lawC (minus (minus (minus (castP [1]) G) (prod lawC G (castP [4]))) G) BlindReads28.ivg)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_grid4h : check (poly cs) 89 1 r_grid4h v_grid4h=true:=by decide
def s_grid4h (g _z : K) : K:=((1-g-g*4-g)/g)
theorem h_grid4h (g z : K) (p : Point cs g z) : val v_grid4h g z=(((1-g-g*4-g)/g)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_grid4h).symm
  have e : val v_grid4h g z=((((1-g)-(g*4))-g)*(g⁻¹)) := by
    simpa only [r_grid4h,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,BlindReads28.inv_true g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by simp [div_eq_mul_inv])

def r_grid4u : Form:=(prod lawC (prod lawC (minus (minus (pw lawC v_grid4h 2) (smul (2) v_grid4h)) (castP [1])) (minus v_grid4h v_hx)) (minus v_grid4h v_hz))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_grid4u : check (poly cs) 506 81 r_grid4u v_grid4u=true:=by decide
def s_grid4u (g z : K) : K:=(BlindProducts.donorU g (val (X cs) g z) 4)
theorem h_grid4u (g z : K) (p : Point cs g z) : val v_grid4u g z=((BlindProducts.donorU g (val (X cs) g z) 4)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_grid4u).symm
  have e : val v_grid4u g z=(((((((1-g-g*4-g)/g)^2)-((2:K)*((1-g-g*4-g)/g)))-1)*(((1-g-g*4-g)/g)-(((val (X cs) g z)-g)/g)))*(((1-g-g*4-g)/g)-(((BlindProducts.zThree g (val (X cs) g z))-g)/g))) := by
    simpa only [r_grid4u,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_grid4h g z p,int_val,h_hx g z p,h_hz g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_n4Wfix0 : Form:=(minus (minus v_W0b2 (prod lawC (minus (castP [2]) (castP [4])) v_W0b1)) (prod lawC (castP [4]) (minus v_W0b1 (prod lawC (minus (castP [2]) (castP [4])) v_W0b0))))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_n4Wfix0 : check (poly cs) 314 1 r_n4Wfix0 v_n4Wfix0=true:=by decide
def s_n4Wfix0 (g z : K) : K:=(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 4 (2-4) FiveCardinal.Site.zero)
theorem h_n4Wfix0 (g z : K) (p : Point cs g z) : val v_n4Wfix0 g z=((FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 4 (2-4) FiveCardinal.Site.zero)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_n4Wfix0).symm
  have e : val v_n4Wfix0 g z=(((BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.zero 2)-((2-4)*(BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.zero 1)))-(4*((BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.zero 1)-((2-4)*(BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.zero 0))))) := by
    simpa only [r_n4Wfix0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_W0b2 g z p,int_val,h_W0b1 g z p,h_W0b0 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_n4Wfix1 : Form:=(minus (minus v_W1b2 (prod lawC (minus (castP [2]) (castP [4])) v_W1b1)) (prod lawC (castP [4]) (minus v_W1b1 (prod lawC (minus (castP [2]) (castP [4])) v_W1b0))))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_n4Wfix1 : check (poly cs) 314 1 r_n4Wfix1 v_n4Wfix1=true:=by decide
def s_n4Wfix1 (g z : K) : K:=(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 4 (2-4) FiveCardinal.Site.first)
theorem h_n4Wfix1 (g z : K) (p : Point cs g z) : val v_n4Wfix1 g z=((FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 4 (2-4) FiveCardinal.Site.first)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_n4Wfix1).symm
  have e : val v_n4Wfix1 g z=(((BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.first 2)-((2-4)*(BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.first 1)))-(4*((BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.first 1)-((2-4)*(BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.first 0))))) := by
    simpa only [r_n4Wfix1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_W1b2 g z p,int_val,h_W1b1 g z p,h_W1b0 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
