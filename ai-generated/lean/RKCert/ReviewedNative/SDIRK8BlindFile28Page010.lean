module

public import RKCert.ReviewedNative.SDIRK8BlindFile28Page009

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_W2b1 : Form:=(minus (minus BlindReads28.sample_m3 (prod lawC fixed1 BlindReads28.sample_m2)) (prod lawC (castP [0]) (minus BlindReads28.sample_m2 (prod lawC fixed1 BlindReads28.sample_m1))))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_W2b1 : check (poly cs) 471 27 r_W2b1 v_W2b1=true:=by decide
def s_W2b1 (g z : K) : K:=(BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.second 1)
theorem h_W2b1 (g z : K) (p : Point cs g z) : val v_W2b1 g z=((BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.second 1)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_W2b1).symm
  have e : val v_W2b1 g z=(((BlindProducts.Wread g (val (X cs) g z) 3)-((BlindProducts.Xrear g (val (DonorChart.Y cs) g z))*(BlindProducts.Wread g (val (X cs) g z) 2)))-(0*((BlindProducts.Wread g (val (X cs) g z) 2)-((BlindProducts.Xrear g (val (DonorChart.Y cs) g z))*(BlindProducts.Wread g (val (X cs) g z) 1))))) := by
    simpa only [r_W2b1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,BlindReads28.h_m3 g z p,h_xr g z p,BlindReads28.h_m2 g z p,int_val,BlindReads28.h_m1 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_W2b2 : Form:=(minus (minus BlindReads28.sample_m4 (prod lawC fixed1 BlindReads28.sample_m3)) (prod lawC (castP [0]) (minus BlindReads28.sample_m3 (prod lawC fixed1 BlindReads28.sample_m2))))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_W2b2 : check (poly cs) 481 27 r_W2b2 v_W2b2=true:=by decide
def s_W2b2 (g z : K) : K:=(BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.second 2)
theorem h_W2b2 (g z : K) (p : Point cs g z) : val v_W2b2 g z=((BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.second 2)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_W2b2).symm
  have e : val v_W2b2 g z=(((BlindProducts.Wread g (val (X cs) g z) 4)-((BlindProducts.Xrear g (val (DonorChart.Y cs) g z))*(BlindProducts.Wread g (val (X cs) g z) 3)))-(0*((BlindProducts.Wread g (val (X cs) g z) 3)-((BlindProducts.Xrear g (val (DonorChart.Y cs) g z))*(BlindProducts.Wread g (val (X cs) g z) 2))))) := by
    simpa only [r_W2b2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,BlindReads28.h_m4 g z p,h_xr g z p,BlindReads28.h_m3 g z p,int_val,BlindReads28.h_m2 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_Wd0 : Form:=(minus (minus (minus BlindReads28.sample_m3 (prod lawC fixed2 BlindReads28.sample_m2)) (prod lawC fixed1 (minus BlindReads28.sample_m2 (prod lawC fixed2 BlindReads28.sample_m1)))) (prod lawC (castP [0]) (minus (minus BlindReads28.sample_m2 (prod lawC fixed2 BlindReads28.sample_m1)) (prod lawC fixed1 (minus BlindReads28.sample_m1 (prod lawC fixed2 BlindReads28.sample_m0))))))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_Wd0 : check (poly cs) 852 54 r_Wd0 v_Wd0=true:=by decide
def s_Wd0 (g z : K) : K:=(BlindProducts.DonorGrid.donorBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 0)
theorem h_Wd0 (g z : K) (p : Point cs g z) : val v_Wd0 g z=((BlindProducts.DonorGrid.donorBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 0)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_Wd0).symm
  have e : val v_Wd0 g z=((((BlindProducts.Wread g (val (X cs) g z) 3)-((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))*(BlindProducts.Wread g (val (X cs) g z) 2)))-((BlindProducts.Xrear g (val (DonorChart.Y cs) g z))*((BlindProducts.Wread g (val (X cs) g z) 2)-((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))*(BlindProducts.Wread g (val (X cs) g z) 1)))))-(0*(((BlindProducts.Wread g (val (X cs) g z) 2)-((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))*(BlindProducts.Wread g (val (X cs) g z) 1)))-((BlindProducts.Xrear g (val (DonorChart.Y cs) g z))*((BlindProducts.Wread g (val (X cs) g z) 1)-((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))*(BlindProducts.Wread g (val (X cs) g z) 0))))))) := by
    simpa only [r_Wd0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,BlindReads28.h_m3 g z p,h_zr g z p,BlindReads28.h_m2 g z p,h_xr g z p,BlindReads28.h_m1 g z p,int_val,BlindReads28.h_m0 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_Wd1 : Form:=(minus (minus (minus BlindReads28.sample_m4 (prod lawC fixed2 BlindReads28.sample_m3)) (prod lawC fixed1 (minus BlindReads28.sample_m3 (prod lawC fixed2 BlindReads28.sample_m2)))) (prod lawC (castP [0]) (minus (minus BlindReads28.sample_m3 (prod lawC fixed2 BlindReads28.sample_m2)) (prod lawC fixed1 (minus BlindReads28.sample_m2 (prod lawC fixed2 BlindReads28.sample_m1))))))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_Wd1 : check (poly cs) 871 54 r_Wd1 v_Wd1=true:=by decide
def s_Wd1 (g z : K) : K:=(BlindProducts.DonorGrid.donorBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 1)
theorem h_Wd1 (g z : K) (p : Point cs g z) : val v_Wd1 g z=((BlindProducts.DonorGrid.donorBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 1)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_Wd1).symm
  have e : val v_Wd1 g z=((((BlindProducts.Wread g (val (X cs) g z) 4)-((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))*(BlindProducts.Wread g (val (X cs) g z) 3)))-((BlindProducts.Xrear g (val (DonorChart.Y cs) g z))*((BlindProducts.Wread g (val (X cs) g z) 3)-((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))*(BlindProducts.Wread g (val (X cs) g z) 2)))))-(0*(((BlindProducts.Wread g (val (X cs) g z) 3)-((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))*(BlindProducts.Wread g (val (X cs) g z) 2)))-((BlindProducts.Xrear g (val (DonorChart.Y cs) g z))*((BlindProducts.Wread g (val (X cs) g z) 2)-((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))*(BlindProducts.Wread g (val (X cs) g z) 1))))))) := by
    simpa only [r_Wd1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,BlindReads28.h_m4 g z p,h_zr g z p,BlindReads28.h_m3 g z p,h_xr g z p,BlindReads28.h_m2 g z p,int_val,BlindReads28.h_m1 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
