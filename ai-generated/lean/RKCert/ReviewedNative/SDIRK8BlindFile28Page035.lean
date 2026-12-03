module

public import RKCert.ReviewedNative.SDIRK8BlindFile28Page034

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_n5Vfix1 : Form:=(minus (minus v_V1b2 (prod lawC (minus (castP [2]) (castP [5])) v_V1b1)) (prod lawC (castP [5]) (minus v_V1b1 (prod lawC (minus (castP [2]) (castP [5])) v_V1b0))))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_n5Vfix1 : check (poly cs) 474 1 r_n5Vfix1 v_n5Vfix1=true:=by decide
def s_n5Vfix1 (g z : K) : K:=(FiveCardinal.fixedRead (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 5 (2-5) FiveCardinal.Site.first)
theorem h_n5Vfix1 (g z : K) (p : Point cs g z) : val v_n5Vfix1 g z=((FiveCardinal.fixedRead (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 5 (2-5) FiveCardinal.Site.first)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_n5Vfix1).symm
  have e : val v_n5Vfix1 g z=(((BlindProducts.DonorGrid.fixedBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.first 2)-((2-5)*(BlindProducts.DonorGrid.fixedBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.first 1)))-(5*((BlindProducts.DonorGrid.fixedBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.first 1)-((2-5)*(BlindProducts.DonorGrid.fixedBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.first 0))))) := by
    simpa only [r_n5Vfix1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_V1b2 g z p,int_val,h_V1b1 g z p,h_V1b0 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_n5Vdon : Form:=(minus v_Vd1 (prod lawC (minus (castP [2]) (castP [5])) v_Vd0))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_n5Vdon : check (poly cs) 330 1 r_n5Vdon v_n5Vdon=true:=by decide
def s_n5Vdon (g z : K) : K:=(FiveCardinal.donorRead (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) (2-5))
theorem h_n5Vdon (g z : K) (p : Point cs g z) : val v_n5Vdon g z=((FiveCardinal.donorRead (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) (2-5))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_n5Vdon).symm
  have e : val v_n5Vdon g z=((BlindProducts.DonorGrid.donorBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 1)-((2-5)*(BlindProducts.DonorGrid.donorBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 0))) := by
    simpa only [r_n5Vdon,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_Vd1 g z p,int_val,h_Vd0 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rw [BlindProducts.DonorGrid.donor_from_base])

def r_lambda5 : Form:=(minus (prod lawC ratio1 v_n5Wfix1) v_n5Vfix1)
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_lambda5 : check (poly cs) 602 27 r_lambda5 v_lambda5=true:=by decide
def s_lambda5 (g z : K) : K:=(FiveCardinal.lambda (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 5 (2-5) ((file g z).ratio .first))
theorem h_lambda5 (g z : K) (p : Point cs g z) : val v_lambda5 g z=((FiveCardinal.lambda (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 5 (2-5) ((file g z).ratio .first))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_lambda5).symm
  have e : val v_lambda5 g z=(((val ratio1 g z)*(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 5 (2-5) FiveCardinal.Site.first))-(FiveCardinal.fixedRead (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 5 (2-5) FiveCardinal.Site.first)) := by
    simpa only [r_lambda5,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_n5Wfix1 g z p,h_n5Vfix1 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_nH5 : Form:=(together (together (together (prod lawC (prod lawC (prod lawC (castP [5]) (minus (castP [5]) fixed1)) (minus (castP [5]) fixed2)) (minus BlindReads28.sample_sq1 (prod lawC (minus (castP [2]) (castP [5])) BlindReads28.sample_sq0))) (prod lawC (prod lawC (prod lawC rfix0 (prod lawC (minus (castP [5]) fixed1) (prod lawC (minus (castP [5]) fixed2) (castP [1])))) v_n5Wfix0) di0)) (prod lawC (prod lawC (prod lawC rfix1 (prod lawC (minus (castP [5]) (castP [0])) (prod lawC (minus (castP [5]) fixed2) (castP [1])))) v_n5Wfix1) di1)) (prod lawC (prod lawC (prod lawC rfix2 (prod lawC (minus (castP [5]) (castP [0])) (prod lawC (minus (castP [5]) fixed1) (castP [1])))) v_n5Wfix2) di2))
set_option exponentiation.threshold 4096 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_nH5 : check (poly cs) 2192 108 r_nH5 v_nH5=true:=by decide
def s_nH5 (g z : K) : K:=(FiveCardinal.H (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Ksquare g (val (X cs) g z) 0) (BlindProducts.Ksquare g (val (X cs) g z) 1) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 5 (2-5) (BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z)) (file g z).denInv)
theorem h_nH5 (g z : K) (p : Point cs g z) : val v_nH5 g z=((FiveCardinal.H (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Ksquare g (val (X cs) g z) 0) (BlindProducts.Ksquare g (val (X cs) g z) 1) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 5 (2-5) (BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z)) (file g z).denInv)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_nH5).symm
  have e : val v_nH5 g z=((((((5*(5-(BlindProducts.Xrear g (val (DonorChart.Y cs) g z))))*(5-(BlindProducts.Zrear g (val (DonorChart.Y cs) g z))))*((BlindProducts.Ksquare g (val (X cs) g z) 1)-((2-5)*(BlindProducts.Ksquare g (val (X cs) g z) 0))))+((((BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) FiveCardinal.Site.zero)*((5-(BlindProducts.Xrear g (val (DonorChart.Y cs) g z)))*((5-(BlindProducts.Zrear g (val (DonorChart.Y cs) g z)))*1)))*(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 5 (2-5) FiveCardinal.Site.zero))*(val di0 g z)))+((((BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) FiveCardinal.Site.first)*((5-0)*((5-(BlindProducts.Zrear g (val (DonorChart.Y cs) g z)))*1)))*(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 5 (2-5) FiveCardinal.Site.first))*(val di1 g z)))+((((BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) FiveCardinal.Site.second)*((5-0)*((5-(BlindProducts.Xrear g (val (DonorChart.Y cs) g z)))*1)))*(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 5 (2-5) FiveCardinal.Site.second))*(val di2 g z))) := by
    simpa only [r_nH5,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,h_xr g z p,h_zr g z p,BlindReads28.h_square1 g z p,BlindReads28.h_square0 g z p,h_fixedScale0 g z p,h_n5Wfix0 g z p,h_fixedScale1 g z p,h_n5Wfix1 g z p,h_fixedScale2 g z p,h_n5Wfix2 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
