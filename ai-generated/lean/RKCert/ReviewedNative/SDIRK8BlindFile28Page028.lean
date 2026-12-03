module

public import RKCert.ReviewedNative.SDIRK8BlindFile28Page027

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_n3Vfix1 : Form:=(minus (minus v_V1b2 (prod lawC (minus (castP [2]) (castP [3])) v_V1b1)) (prod lawC (castP [3]) (minus v_V1b1 (prod lawC (minus (castP [2]) (castP [3])) v_V1b0))))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_n3Vfix1 : check (poly cs) 473 1 r_n3Vfix1 v_n3Vfix1=true:=by decide
def s_n3Vfix1 (g z : K) : K:=(FiveCardinal.fixedRead (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 3 (2-3) FiveCardinal.Site.first)
theorem h_n3Vfix1 (g z : K) (p : Point cs g z) : val v_n3Vfix1 g z=((FiveCardinal.fixedRead (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 3 (2-3) FiveCardinal.Site.first)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_n3Vfix1).symm
  have e : val v_n3Vfix1 g z=(((BlindProducts.DonorGrid.fixedBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.first 2)-((2-3)*(BlindProducts.DonorGrid.fixedBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.first 1)))-(3*((BlindProducts.DonorGrid.fixedBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.first 1)-((2-3)*(BlindProducts.DonorGrid.fixedBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.first 0))))) := by
    simpa only [r_n3Vfix1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_V1b2 g z p,int_val,h_V1b1 g z p,h_V1b0 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_n3Vdon : Form:=(minus v_Vd1 (prod lawC (minus (castP [2]) (castP [3])) v_Vd0))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_n3Vdon : check (poly cs) 331 1 r_n3Vdon v_n3Vdon=true:=by decide
def s_n3Vdon (g z : K) : K:=(FiveCardinal.donorRead (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) (2-3))
theorem h_n3Vdon (g z : K) (p : Point cs g z) : val v_n3Vdon g z=((FiveCardinal.donorRead (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) (2-3))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_n3Vdon).symm
  have e : val v_n3Vdon g z=((BlindProducts.DonorGrid.donorBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 1)-((2-3)*(BlindProducts.DonorGrid.donorBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 0))) := by
    simpa only [r_n3Vdon,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_Vd1 g z p,int_val,h_Vd0 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rw [BlindProducts.DonorGrid.donor_from_base])

def r_lambda3 : Form:=(minus (prod lawC ratio1 v_n3Wfix1) v_n3Vfix1)
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_lambda3 : check (poly cs) 603 27 r_lambda3 v_lambda3=true:=by decide
def s_lambda3 (g z : K) : K:=(FiveCardinal.lambda (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 3 (2-3) ((file g z).ratio .first))
theorem h_lambda3 (g z : K) (p : Point cs g z) : val v_lambda3 g z=((FiveCardinal.lambda (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 3 (2-3) ((file g z).ratio .first))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_lambda3).symm
  have e : val v_lambda3 g z=(((val ratio1 g z)*(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 3 (2-3) FiveCardinal.Site.first))-(FiveCardinal.fixedRead (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 3 (2-3) FiveCardinal.Site.first)) := by
    simpa only [r_lambda3,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_n3Wfix1 g z p,h_n3Vfix1 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_nH3 : Form:=(together (together (together (prod lawC (prod lawC (prod lawC (castP [3]) (minus (castP [3]) fixed1)) (minus (castP [3]) fixed2)) (minus BlindReads28.sample_sq1 (prod lawC (minus (castP [2]) (castP [3])) BlindReads28.sample_sq0))) (prod lawC (prod lawC (prod lawC rfix0 (prod lawC (minus (castP [3]) fixed1) (prod lawC (minus (castP [3]) fixed2) (castP [1])))) v_n3Wfix0) di0)) (prod lawC (prod lawC (prod lawC rfix1 (prod lawC (minus (castP [3]) (castP [0])) (prod lawC (minus (castP [3]) fixed2) (castP [1])))) v_n3Wfix1) di1)) (prod lawC (prod lawC (prod lawC rfix2 (prod lawC (minus (castP [3]) (castP [0])) (prod lawC (minus (castP [3]) fixed1) (castP [1])))) v_n3Wfix2) di2))
set_option exponentiation.threshold 4096 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_nH3 : check (poly cs) 2192 108 r_nH3 v_nH3=true:=by decide
def s_nH3 (g z : K) : K:=(FiveCardinal.H (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Ksquare g (val (X cs) g z) 0) (BlindProducts.Ksquare g (val (X cs) g z) 1) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 3 (2-3) (BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z)) (file g z).denInv)
theorem h_nH3 (g z : K) (p : Point cs g z) : val v_nH3 g z=((FiveCardinal.H (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Ksquare g (val (X cs) g z) 0) (BlindProducts.Ksquare g (val (X cs) g z) 1) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 3 (2-3) (BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z)) (file g z).denInv)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_nH3).symm
  have e : val v_nH3 g z=((((((3*(3-(BlindProducts.Xrear g (val (DonorChart.Y cs) g z))))*(3-(BlindProducts.Zrear g (val (DonorChart.Y cs) g z))))*((BlindProducts.Ksquare g (val (X cs) g z) 1)-((2-3)*(BlindProducts.Ksquare g (val (X cs) g z) 0))))+((((BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) FiveCardinal.Site.zero)*((3-(BlindProducts.Xrear g (val (DonorChart.Y cs) g z)))*((3-(BlindProducts.Zrear g (val (DonorChart.Y cs) g z)))*1)))*(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 3 (2-3) FiveCardinal.Site.zero))*(val di0 g z)))+((((BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) FiveCardinal.Site.first)*((3-0)*((3-(BlindProducts.Zrear g (val (DonorChart.Y cs) g z)))*1)))*(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 3 (2-3) FiveCardinal.Site.first))*(val di1 g z)))+((((BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) FiveCardinal.Site.second)*((3-0)*((3-(BlindProducts.Xrear g (val (DonorChart.Y cs) g z)))*1)))*(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 3 (2-3) FiveCardinal.Site.second))*(val di2 g z))) := by
    simpa only [r_nH3,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,h_xr g z p,h_zr g z p,BlindReads28.h_square1 g z p,BlindReads28.h_square0 g z p,h_fixedScale0 g z p,h_n3Wfix0 g z p,h_fixedScale1 g z p,h_n3Wfix1 g z p,h_fixedScale2 g z p,h_n3Wfix2 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
