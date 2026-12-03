module

public import RKCert.ReviewedNative.SDIRK8BlindFile28Page038

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_lambda6 : Form:=(minus (prod lawC ratio1 v_n6Wfix1) v_n6Vfix1)
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_lambda6 : check (poly cs) 607 27 r_lambda6 v_lambda6=true:=by decide
def s_lambda6 (g z : K) : K:=(FiveCardinal.lambda (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 6 (2-6) ((file g z).ratio .first))
theorem h_lambda6 (g z : K) (p : Point cs g z) : val v_lambda6 g z=((FiveCardinal.lambda (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 6 (2-6) ((file g z).ratio .first))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_lambda6).symm
  have e : val v_lambda6 g z=(((val ratio1 g z)*(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 6 (2-6) FiveCardinal.Site.first))-(FiveCardinal.fixedRead (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 6 (2-6) FiveCardinal.Site.first)) := by
    simpa only [r_lambda6,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_n6Wfix1 g z p,h_n6Vfix1 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_nH6 : Form:=(together (together (together (prod lawC (prod lawC (prod lawC (castP [6]) (minus (castP [6]) fixed1)) (minus (castP [6]) fixed2)) (minus BlindReads28.sample_sq1 (prod lawC (minus (castP [2]) (castP [6])) BlindReads28.sample_sq0))) (prod lawC (prod lawC (prod lawC rfix0 (prod lawC (minus (castP [6]) fixed1) (prod lawC (minus (castP [6]) fixed2) (castP [1])))) v_n6Wfix0) di0)) (prod lawC (prod lawC (prod lawC rfix1 (prod lawC (minus (castP [6]) (castP [0])) (prod lawC (minus (castP [6]) fixed2) (castP [1])))) v_n6Wfix1) di1)) (prod lawC (prod lawC (prod lawC rfix2 (prod lawC (minus (castP [6]) (castP [0])) (prod lawC (minus (castP [6]) fixed1) (castP [1])))) v_n6Wfix2) di2))
set_option exponentiation.threshold 4096 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_nH6 : check (poly cs) 2196 108 r_nH6 v_nH6=true:=by decide
def s_nH6 (g z : K) : K:=(FiveCardinal.H (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Ksquare g (val (X cs) g z) 0) (BlindProducts.Ksquare g (val (X cs) g z) 1) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 6 (2-6) (BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z)) (file g z).denInv)
theorem h_nH6 (g z : K) (p : Point cs g z) : val v_nH6 g z=((FiveCardinal.H (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Ksquare g (val (X cs) g z) 0) (BlindProducts.Ksquare g (val (X cs) g z) 1) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 6 (2-6) (BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z)) (file g z).denInv)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_nH6).symm
  have e : val v_nH6 g z=((((((6*(6-(BlindProducts.Xrear g (val (DonorChart.Y cs) g z))))*(6-(BlindProducts.Zrear g (val (DonorChart.Y cs) g z))))*((BlindProducts.Ksquare g (val (X cs) g z) 1)-((2-6)*(BlindProducts.Ksquare g (val (X cs) g z) 0))))+((((BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) FiveCardinal.Site.zero)*((6-(BlindProducts.Xrear g (val (DonorChart.Y cs) g z)))*((6-(BlindProducts.Zrear g (val (DonorChart.Y cs) g z)))*1)))*(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 6 (2-6) FiveCardinal.Site.zero))*(val di0 g z)))+((((BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) FiveCardinal.Site.first)*((6-0)*((6-(BlindProducts.Zrear g (val (DonorChart.Y cs) g z)))*1)))*(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 6 (2-6) FiveCardinal.Site.first))*(val di1 g z)))+((((BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) FiveCardinal.Site.second)*((6-0)*((6-(BlindProducts.Xrear g (val (DonorChart.Y cs) g z)))*1)))*(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 6 (2-6) FiveCardinal.Site.second))*(val di2 g z))) := by
    simpa only [r_nH6,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,h_xr g z p,h_zr g z p,BlindReads28.h_square1 g z p,BlindReads28.h_square0 g z p,h_fixedScale0 g z p,h_n6Wfix0 g z p,h_fixedScale1 g z p,h_n6Wfix1 g z p,h_fixedScale2 g z p,h_n6Wfix2 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_sampleRaw6 : Form:=(minus (prod lawC v_nH6 (together v_n6Vdon v_lambda6)) (prod lawC v_grid6u (pw lawC v_n6Wdon 2)))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_sampleRaw6 : check (poly cs) 2023 54 r_sampleRaw6 v_sampleRaw6=true:=by decide
def s_sampleRaw6 (g z : K) : K:=(BlindProducts.rawCheck (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) 6)
theorem h_sampleRaw6 (g z : K) (p : Point cs g z) : val v_sampleRaw6 g z=((BlindProducts.rawCheck (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) 6)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_sampleRaw6).symm
  have e : val v_sampleRaw6 g z=(((FiveCardinal.H (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Ksquare g (val (X cs) g z) 0) (BlindProducts.Ksquare g (val (X cs) g z) 1) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 6 (2-6) (BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z)) (file g z).denInv)*((FiveCardinal.donorRead (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) (2-6))+(FiveCardinal.lambda (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 6 (2-6) ((file g z).ratio .first))))-((BlindProducts.donorU g (val (X cs) g z) 6)*((FiveCardinal.donorRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) (2-6))^2))) := by
    simpa only [r_sampleRaw6,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_nH6 g z p,h_n6Vdon g z p,h_lambda6 g z p,h_grid6u g z p,h_n6Wdon g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_sampleA6 : Form:=(together BlindBez28.a0 (prod lawC (castP [6]) (together BlindBez28.a1 (prod lawC (castP [6]) (together BlindBez28.a2 (prod lawC (castP [6]) (together BlindBez28.a3 (prod lawC (castP [6]) (together BlindBez28.a4 (prod lawC (castP [6]) (together BlindBez28.a5 (prod lawC (castP [6]) (together BlindBez28.a6 (prod lawC (castP [6]) (castP [0])))))))))))))))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_sampleA6 : check (poly cs) 1647 1 r_sampleA6 v_sampleRaw6=true:=by decide
def s_sampleA6 (g z : K) : K:=(SexticDonorBezout.sextic (BlindBez28.A g z) 6)
theorem h_sampleA6 (g z : K) (p : Point cs g z) : val v_sampleRaw6 g z=((SexticDonorBezout.sextic (BlindBez28.A g z) 6)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_sampleA6).symm
  have e : val v_sampleRaw6 g z=((val BlindBez28.a0 g z)+(6*((val BlindBez28.a1 g z)+(6*((val BlindBez28.a2 g z)+(6*((val BlindBez28.a3 g z)+(6*((val BlindBez28.a4 g z)+(6*((val BlindBez28.a5 g z)+(6*((val BlindBez28.a6 g z)+(6*0)))))))))))))) := by
    simpa only [r_sampleA6,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
