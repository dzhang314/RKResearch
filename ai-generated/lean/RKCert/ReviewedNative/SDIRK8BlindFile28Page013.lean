module

public import RKCert.ReviewedNative.SDIRK8BlindFile28Page012

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_V2b2 : Form:=(minus (minus BlindReads28.sample_v4 (prod lawC fixed1 BlindReads28.sample_v3)) (prod lawC (castP [0]) (minus BlindReads28.sample_v3 (prod lawC fixed1 BlindReads28.sample_v2))))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_V2b2 : check (poly cs) 651 27 r_V2b2 v_V2b2=true:=by decide
def s_V2b2 (g z : K) : K:=(BlindProducts.DonorGrid.fixedBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.second 2)
theorem h_V2b2 (g z : K) (p : Point cs g z) : val v_V2b2 g z=((BlindProducts.DonorGrid.fixedBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.second 2)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_V2b2).symm
  have e : val v_V2b2 g z=(((BlindProducts.VR g (val (X cs) g z) 4)-((BlindProducts.Xrear g (val (DonorChart.Y cs) g z))*(BlindProducts.VR g (val (X cs) g z) 3)))-(0*((BlindProducts.VR g (val (X cs) g z) 3)-((BlindProducts.Xrear g (val (DonorChart.Y cs) g z))*(BlindProducts.VR g (val (X cs) g z) 2))))) := by
    simpa only [r_V2b2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,BlindReads28.h_mask4 g z p,h_xr g z p,BlindReads28.h_mask3 g z p,int_val,BlindReads28.h_mask2 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_Vd0 : Form:=(minus (minus (minus BlindReads28.sample_v3 (prod lawC fixed2 BlindReads28.sample_v2)) (prod lawC fixed1 (minus BlindReads28.sample_v2 (prod lawC fixed2 BlindReads28.sample_v1)))) (prod lawC (castP [0]) (minus (minus BlindReads28.sample_v2 (prod lawC fixed2 BlindReads28.sample_v1)) (prod lawC fixed1 (minus BlindReads28.sample_v1 (prod lawC fixed2 BlindReads28.sample_v0))))))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_Vd0 : check (poly cs) 1122 54 r_Vd0 v_Vd0=true:=by decide
def s_Vd0 (g z : K) : K:=(BlindProducts.DonorGrid.donorBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 0)
theorem h_Vd0 (g z : K) (p : Point cs g z) : val v_Vd0 g z=((BlindProducts.DonorGrid.donorBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 0)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_Vd0).symm
  have e : val v_Vd0 g z=((((BlindProducts.VR g (val (X cs) g z) 3)-((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))*(BlindProducts.VR g (val (X cs) g z) 2)))-((BlindProducts.Xrear g (val (DonorChart.Y cs) g z))*((BlindProducts.VR g (val (X cs) g z) 2)-((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))*(BlindProducts.VR g (val (X cs) g z) 1)))))-(0*(((BlindProducts.VR g (val (X cs) g z) 2)-((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))*(BlindProducts.VR g (val (X cs) g z) 1)))-((BlindProducts.Xrear g (val (DonorChart.Y cs) g z))*((BlindProducts.VR g (val (X cs) g z) 1)-((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))*(BlindProducts.VR g (val (X cs) g z) 0))))))) := by
    simpa only [r_Vd0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,BlindReads28.h_mask3 g z p,h_zr g z p,BlindReads28.h_mask2 g z p,h_xr g z p,BlindReads28.h_mask1 g z p,int_val,BlindReads28.h_mask0 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_Vd1 : Form:=(minus (minus (minus BlindReads28.sample_v4 (prod lawC fixed2 BlindReads28.sample_v3)) (prod lawC fixed1 (minus BlindReads28.sample_v3 (prod lawC fixed2 BlindReads28.sample_v2)))) (prod lawC (castP [0]) (minus (minus BlindReads28.sample_v3 (prod lawC fixed2 BlindReads28.sample_v2)) (prod lawC fixed1 (minus BlindReads28.sample_v2 (prod lawC fixed2 BlindReads28.sample_v1))))))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_Vd1 : check (poly cs) 1163 54 r_Vd1 v_Vd1=true:=by decide
def s_Vd1 (g z : K) : K:=(BlindProducts.DonorGrid.donorBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 1)
theorem h_Vd1 (g z : K) (p : Point cs g z) : val v_Vd1 g z=((BlindProducts.DonorGrid.donorBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 1)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_Vd1).symm
  have e : val v_Vd1 g z=((((BlindProducts.VR g (val (X cs) g z) 4)-((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))*(BlindProducts.VR g (val (X cs) g z) 3)))-((BlindProducts.Xrear g (val (DonorChart.Y cs) g z))*((BlindProducts.VR g (val (X cs) g z) 3)-((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))*(BlindProducts.VR g (val (X cs) g z) 2)))))-(0*(((BlindProducts.VR g (val (X cs) g z) 3)-((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))*(BlindProducts.VR g (val (X cs) g z) 2)))-((BlindProducts.Xrear g (val (DonorChart.Y cs) g z))*((BlindProducts.VR g (val (X cs) g z) 2)-((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))*(BlindProducts.VR g (val (X cs) g z) 1))))))) := by
    simpa only [r_Vd1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,BlindReads28.h_mask4 g z p,h_zr g z p,BlindReads28.h_mask3 g z p,h_xr g z p,BlindReads28.h_mask2 g z p,int_val,BlindReads28.h_mask1 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_grid0h : Form:=(prod lawC (minus (minus (minus (castP [1]) G) (prod lawC G (castP [0]))) G) BlindReads28.ivg)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_grid0h : check (poly cs) 88 1 r_grid0h v_grid0h=true:=by decide
def s_grid0h (g _z : K) : K:=((1-g-g*0-g)/g)
theorem h_grid0h (g z : K) (p : Point cs g z) : val v_grid0h g z=(((1-g-g*0-g)/g)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_grid0h).symm
  have e : val v_grid0h g z=((((1-g)-(g*0))-g)*(g⁻¹)) := by
    simpa only [r_grid0h,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,BlindReads28.inv_true g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by simp [div_eq_mul_inv])

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
