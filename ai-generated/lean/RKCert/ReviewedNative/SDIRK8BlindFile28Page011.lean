module

public import RKCert.ReviewedNative.SDIRK8BlindFile28Page010

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_V0b0 : Form:=(minus (minus BlindReads28.sample_v2 (prod lawC fixed2 BlindReads28.sample_v1)) (prod lawC fixed1 (minus BlindReads28.sample_v1 (prod lawC fixed2 BlindReads28.sample_v0))))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_V0b0 : check (poly cs) 735 54 r_V0b0 v_V0b0=true:=by decide
def s_V0b0 (g z : K) : K:=(BlindProducts.DonorGrid.fixedBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.zero 0)
theorem h_V0b0 (g z : K) (p : Point cs g z) : val v_V0b0 g z=((BlindProducts.DonorGrid.fixedBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.zero 0)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_V0b0).symm
  have e : val v_V0b0 g z=(((BlindProducts.VR g (val (X cs) g z) 2)-((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))*(BlindProducts.VR g (val (X cs) g z) 1)))-((BlindProducts.Xrear g (val (DonorChart.Y cs) g z))*((BlindProducts.VR g (val (X cs) g z) 1)-((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))*(BlindProducts.VR g (val (X cs) g z) 0))))) := by
    simpa only [r_V0b0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,BlindReads28.h_mask2 g z p,h_zr g z p,BlindReads28.h_mask1 g z p,h_xr g z p,BlindReads28.h_mask0 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_V0b1 : Form:=(minus (minus BlindReads28.sample_v3 (prod lawC fixed2 BlindReads28.sample_v2)) (prod lawC fixed1 (minus BlindReads28.sample_v2 (prod lawC fixed2 BlindReads28.sample_v1))))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_V0b1 : check (poly cs) 762 54 r_V0b1 v_V0b1=true:=by decide
def s_V0b1 (g z : K) : K:=(BlindProducts.DonorGrid.fixedBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.zero 1)
theorem h_V0b1 (g z : K) (p : Point cs g z) : val v_V0b1 g z=((BlindProducts.DonorGrid.fixedBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.zero 1)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_V0b1).symm
  have e : val v_V0b1 g z=(((BlindProducts.VR g (val (X cs) g z) 3)-((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))*(BlindProducts.VR g (val (X cs) g z) 2)))-((BlindProducts.Xrear g (val (DonorChart.Y cs) g z))*((BlindProducts.VR g (val (X cs) g z) 2)-((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))*(BlindProducts.VR g (val (X cs) g z) 1))))) := by
    simpa only [r_V0b1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,BlindReads28.h_mask3 g z p,h_zr g z p,BlindReads28.h_mask2 g z p,h_xr g z p,BlindReads28.h_mask1 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_V0b2 : Form:=(minus (minus BlindReads28.sample_v4 (prod lawC fixed2 BlindReads28.sample_v3)) (prod lawC fixed1 (minus BlindReads28.sample_v3 (prod lawC fixed2 BlindReads28.sample_v2))))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_V0b2 : check (poly cs) 783 54 r_V0b2 v_V0b2=true:=by decide
def s_V0b2 (g z : K) : K:=(BlindProducts.DonorGrid.fixedBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.zero 2)
theorem h_V0b2 (g z : K) (p : Point cs g z) : val v_V0b2 g z=((BlindProducts.DonorGrid.fixedBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.zero 2)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_V0b2).symm
  have e : val v_V0b2 g z=(((BlindProducts.VR g (val (X cs) g z) 4)-((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))*(BlindProducts.VR g (val (X cs) g z) 3)))-((BlindProducts.Xrear g (val (DonorChart.Y cs) g z))*((BlindProducts.VR g (val (X cs) g z) 3)-((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))*(BlindProducts.VR g (val (X cs) g z) 2))))) := by
    simpa only [r_V0b2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,BlindReads28.h_mask4 g z p,h_zr g z p,BlindReads28.h_mask3 g z p,h_xr g z p,BlindReads28.h_mask2 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_V1b0 : Form:=(minus (minus BlindReads28.sample_v2 (prod lawC fixed2 BlindReads28.sample_v1)) (prod lawC (castP [0]) (minus BlindReads28.sample_v1 (prod lawC fixed2 BlindReads28.sample_v0))))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_V1b0 : check (poly cs) 599 27 r_V1b0 v_V1b0=true:=by decide
def s_V1b0 (g z : K) : K:=(BlindProducts.DonorGrid.fixedBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.first 0)
theorem h_V1b0 (g z : K) (p : Point cs g z) : val v_V1b0 g z=((BlindProducts.DonorGrid.fixedBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.first 0)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_V1b0).symm
  have e : val v_V1b0 g z=(((BlindProducts.VR g (val (X cs) g z) 2)-((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))*(BlindProducts.VR g (val (X cs) g z) 1)))-(0*((BlindProducts.VR g (val (X cs) g z) 1)-((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))*(BlindProducts.VR g (val (X cs) g z) 0))))) := by
    simpa only [r_V1b0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,BlindReads28.h_mask2 g z p,h_zr g z p,BlindReads28.h_mask1 g z p,int_val,BlindReads28.h_mask0 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
