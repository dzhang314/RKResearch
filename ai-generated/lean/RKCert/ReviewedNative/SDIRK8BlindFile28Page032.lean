module

public import RKCert.ReviewedNative.SDIRK8BlindFile28Page031

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_lambda4 : Form:=(minus (prod lawC ratio1 v_n4Wfix1) v_n4Vfix1)
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_lambda4 : check (poly cs) 604 27 r_lambda4 v_lambda4=true:=by decide
def s_lambda4 (g z : K) : K:=(FiveCardinal.lambda (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 4 (2-4) ((file g z).ratio .first))
theorem h_lambda4 (g z : K) (p : Point cs g z) : val v_lambda4 g z=((FiveCardinal.lambda (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 4 (2-4) ((file g z).ratio .first))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_lambda4).symm
  have e : val v_lambda4 g z=(((val ratio1 g z)*(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 4 (2-4) FiveCardinal.Site.first))-(FiveCardinal.fixedRead (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 4 (2-4) FiveCardinal.Site.first)) := by
    simpa only [r_lambda4,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_n4Wfix1 g z p,h_n4Vfix1 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_nH4 : Form:=(together (together (together (prod lawC (prod lawC (prod lawC (castP [4]) (minus (castP [4]) fixed1)) (minus (castP [4]) fixed2)) (minus BlindReads28.sample_sq1 (prod lawC (minus (castP [2]) (castP [4])) BlindReads28.sample_sq0))) (prod lawC (prod lawC (prod lawC rfix0 (prod lawC (minus (castP [4]) fixed1) (prod lawC (minus (castP [4]) fixed2) (castP [1])))) v_n4Wfix0) di0)) (prod lawC (prod lawC (prod lawC rfix1 (prod lawC (minus (castP [4]) (castP [0])) (prod lawC (minus (castP [4]) fixed2) (castP [1])))) v_n4Wfix1) di1)) (prod lawC (prod lawC (prod lawC rfix2 (prod lawC (minus (castP [4]) (castP [0])) (prod lawC (minus (castP [4]) fixed1) (castP [1])))) v_n4Wfix2) di2))
set_option exponentiation.threshold 4096 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_nH4 : check (poly cs) 2188 108 r_nH4 v_nH4=true:=by decide
def s_nH4 (g z : K) : K:=(FiveCardinal.H (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Ksquare g (val (X cs) g z) 0) (BlindProducts.Ksquare g (val (X cs) g z) 1) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 4 (2-4) (BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z)) (file g z).denInv)
theorem h_nH4 (g z : K) (p : Point cs g z) : val v_nH4 g z=((FiveCardinal.H (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Ksquare g (val (X cs) g z) 0) (BlindProducts.Ksquare g (val (X cs) g z) 1) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 4 (2-4) (BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z)) (file g z).denInv)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_nH4).symm
  have e : val v_nH4 g z=((((((4*(4-(BlindProducts.Xrear g (val (DonorChart.Y cs) g z))))*(4-(BlindProducts.Zrear g (val (DonorChart.Y cs) g z))))*((BlindProducts.Ksquare g (val (X cs) g z) 1)-((2-4)*(BlindProducts.Ksquare g (val (X cs) g z) 0))))+((((BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) FiveCardinal.Site.zero)*((4-(BlindProducts.Xrear g (val (DonorChart.Y cs) g z)))*((4-(BlindProducts.Zrear g (val (DonorChart.Y cs) g z)))*1)))*(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 4 (2-4) FiveCardinal.Site.zero))*(val di0 g z)))+((((BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) FiveCardinal.Site.first)*((4-0)*((4-(BlindProducts.Zrear g (val (DonorChart.Y cs) g z)))*1)))*(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 4 (2-4) FiveCardinal.Site.first))*(val di1 g z)))+((((BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) FiveCardinal.Site.second)*((4-0)*((4-(BlindProducts.Xrear g (val (DonorChart.Y cs) g z)))*1)))*(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 4 (2-4) FiveCardinal.Site.second))*(val di2 g z))) := by
    simpa only [r_nH4,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,h_xr g z p,h_zr g z p,BlindReads28.h_square1 g z p,BlindReads28.h_square0 g z p,h_fixedScale0 g z p,h_n4Wfix0 g z p,h_fixedScale1 g z p,h_n4Wfix1 g z p,h_fixedScale2 g z p,h_n4Wfix2 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_sampleRaw4 : Form:=(minus (prod lawC v_nH4 (together v_n4Vdon v_lambda4)) (prod lawC v_grid4u (pw lawC v_n4Wdon 2)))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_sampleRaw4 : check (poly cs) 2017 54 r_sampleRaw4 v_sampleRaw4=true:=by decide
def s_sampleRaw4 (g z : K) : K:=(BlindProducts.rawCheck (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) 4)
theorem h_sampleRaw4 (g z : K) (p : Point cs g z) : val v_sampleRaw4 g z=((BlindProducts.rawCheck (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) 4)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_sampleRaw4).symm
  have e : val v_sampleRaw4 g z=(((FiveCardinal.H (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Ksquare g (val (X cs) g z) 0) (BlindProducts.Ksquare g (val (X cs) g z) 1) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 4 (2-4) (BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z)) (file g z).denInv)*((FiveCardinal.donorRead (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) (2-4))+(FiveCardinal.lambda (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 4 (2-4) ((file g z).ratio .first))))-((BlindProducts.donorU g (val (X cs) g z) 4)*((FiveCardinal.donorRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) (2-4))^2))) := by
    simpa only [r_sampleRaw4,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_nH4 g z p,h_n4Vdon g z p,h_lambda4 g z p,h_grid4u g z p,h_n4Wdon g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_sampleA4 : Form:=(together BlindBez28.a0 (prod lawC (castP [4]) (together BlindBez28.a1 (prod lawC (castP [4]) (together BlindBez28.a2 (prod lawC (castP [4]) (together BlindBez28.a3 (prod lawC (castP [4]) (together BlindBez28.a4 (prod lawC (castP [4]) (together BlindBez28.a5 (prod lawC (castP [4]) (together BlindBez28.a6 (prod lawC (castP [4]) (castP [0])))))))))))))))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_sampleA4 : check (poly cs) 1648 1 r_sampleA4 v_sampleRaw4=true:=by decide
def s_sampleA4 (g z : K) : K:=(SexticDonorBezout.sextic (BlindBez28.A g z) 4)
theorem h_sampleA4 (g z : K) (p : Point cs g z) : val v_sampleRaw4 g z=((SexticDonorBezout.sextic (BlindBez28.A g z) 4)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_sampleA4).symm
  have e : val v_sampleRaw4 g z=((val BlindBez28.a0 g z)+(4*((val BlindBez28.a1 g z)+(4*((val BlindBez28.a2 g z)+(4*((val BlindBez28.a3 g z)+(4*((val BlindBez28.a4 g z)+(4*((val BlindBez28.a5 g z)+(4*((val BlindBez28.a6 g z)+(4*0)))))))))))))) := by
    simpa only [r_sampleA4,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
