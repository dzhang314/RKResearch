module

public import RKCert.ReviewedNative.SDIRK8BlindFile28Page024

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_oR2 : Form:=(prod lawC ratio0 v_n2Wfix0)
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_oR2 : check (poly cs) 598 27 r_oR2 v_oL2=true:=by decide
def s_oR2 (g z : K) : K:=(BlindProducts.DonorGrid.openingR (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) 2)
theorem h_oR2 (g z : K) (p : Point cs g z) : val v_oL2 g z=((BlindProducts.DonorGrid.openingR (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) 2)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_oR2).symm
  have e : val v_oL2 g z=((val ratio0 g z)*(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 2 (2-2) FiveCardinal.Site.zero)) := by
    simpa only [r_oR2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_n2Wfix0 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_nH2 : Form:=(together (together (together (prod lawC (prod lawC (prod lawC (castP [2]) (minus (castP [2]) fixed1)) (minus (castP [2]) fixed2)) (minus BlindReads28.sample_sq1 (prod lawC (minus (castP [2]) (castP [2])) BlindReads28.sample_sq0))) (prod lawC (prod lawC (prod lawC rfix0 (prod lawC (minus (castP [2]) fixed1) (prod lawC (minus (castP [2]) fixed2) (castP [1])))) v_n2Wfix0) di0)) (prod lawC (prod lawC (prod lawC rfix1 (prod lawC (minus (castP [2]) (castP [0])) (prod lawC (minus (castP [2]) fixed2) (castP [1])))) v_n2Wfix1) di1)) (prod lawC (prod lawC (prod lawC rfix2 (prod lawC (minus (castP [2]) (castP [0])) (prod lawC (minus (castP [2]) fixed1) (castP [1])))) v_n2Wfix2) di2))
set_option exponentiation.threshold 4096 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_nH2 : check (poly cs) 2191 108 r_nH2 v_nH2=true:=by decide
def s_nH2 (g z : K) : K:=(FiveCardinal.H (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Ksquare g (val (X cs) g z) 0) (BlindProducts.Ksquare g (val (X cs) g z) 1) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 2 (2-2) (BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z)) (file g z).denInv)
theorem h_nH2 (g z : K) (p : Point cs g z) : val v_nH2 g z=((FiveCardinal.H (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Ksquare g (val (X cs) g z) 0) (BlindProducts.Ksquare g (val (X cs) g z) 1) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 2 (2-2) (BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z)) (file g z).denInv)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_nH2).symm
  have e : val v_nH2 g z=((((((2*(2-(BlindProducts.Xrear g (val (DonorChart.Y cs) g z))))*(2-(BlindProducts.Zrear g (val (DonorChart.Y cs) g z))))*((BlindProducts.Ksquare g (val (X cs) g z) 1)-((2-2)*(BlindProducts.Ksquare g (val (X cs) g z) 0))))+((((BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) FiveCardinal.Site.zero)*((2-(BlindProducts.Xrear g (val (DonorChart.Y cs) g z)))*((2-(BlindProducts.Zrear g (val (DonorChart.Y cs) g z)))*1)))*(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 2 (2-2) FiveCardinal.Site.zero))*(val di0 g z)))+((((BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) FiveCardinal.Site.first)*((2-0)*((2-(BlindProducts.Zrear g (val (DonorChart.Y cs) g z)))*1)))*(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 2 (2-2) FiveCardinal.Site.first))*(val di1 g z)))+((((BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) FiveCardinal.Site.second)*((2-0)*((2-(BlindProducts.Xrear g (val (DonorChart.Y cs) g z)))*1)))*(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 2 (2-2) FiveCardinal.Site.second))*(val di2 g z))) := by
    simpa only [r_nH2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,h_xr g z p,h_zr g z p,BlindReads28.h_square1 g z p,BlindReads28.h_square0 g z p,h_fixedScale0 g z p,h_n2Wfix0 g z p,h_fixedScale1 g z p,h_n2Wfix1 g z p,h_fixedScale2 g z p,h_n2Wfix2 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_sampleRaw2 : Form:=(minus (prod lawC v_nH2 (together v_n2Vdon v_lambda2)) (prod lawC v_grid2u (pw lawC v_n2Wdon 2)))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_sampleRaw2 : check (poly cs) 2029 54 r_sampleRaw2 v_sampleRaw2=true:=by decide
def s_sampleRaw2 (g z : K) : K:=(BlindProducts.rawCheck (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) 2)
theorem h_sampleRaw2 (g z : K) (p : Point cs g z) : val v_sampleRaw2 g z=((BlindProducts.rawCheck (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) 2)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_sampleRaw2).symm
  have e : val v_sampleRaw2 g z=(((FiveCardinal.H (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Ksquare g (val (X cs) g z) 0) (BlindProducts.Ksquare g (val (X cs) g z) 1) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 2 (2-2) (BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z)) (file g z).denInv)*((FiveCardinal.donorRead (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) (2-2))+(FiveCardinal.lambda (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 2 (2-2) ((file g z).ratio .first))))-((BlindProducts.donorU g (val (X cs) g z) 2)*((FiveCardinal.donorRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) (2-2))^2))) := by
    simpa only [r_sampleRaw2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_nH2 g z p,h_n2Vdon g z p,h_lambda2 g z p,h_grid2u g z p,h_n2Wdon g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_sampleA2 : Form:=(together BlindBez28.a0 (prod lawC (castP [2]) (together BlindBez28.a1 (prod lawC (castP [2]) (together BlindBez28.a2 (prod lawC (castP [2]) (together BlindBez28.a3 (prod lawC (castP [2]) (together BlindBez28.a4 (prod lawC (castP [2]) (together BlindBez28.a5 (prod lawC (castP [2]) (together BlindBez28.a6 (prod lawC (castP [2]) (castP [0])))))))))))))))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_sampleA2 : check (poly cs) 1654 1 r_sampleA2 v_sampleRaw2=true:=by decide
def s_sampleA2 (g z : K) : K:=(SexticDonorBezout.sextic (BlindBez28.A g z) 2)
theorem h_sampleA2 (g z : K) (p : Point cs g z) : val v_sampleRaw2 g z=((SexticDonorBezout.sextic (BlindBez28.A g z) 2)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_sampleA2).symm
  have e : val v_sampleRaw2 g z=((val BlindBez28.a0 g z)+(2*((val BlindBez28.a1 g z)+(2*((val BlindBez28.a2 g z)+(2*((val BlindBez28.a3 g z)+(2*((val BlindBez28.a4 g z)+(2*((val BlindBez28.a5 g z)+(2*((val BlindBez28.a6 g z)+(2*0)))))))))))))) := by
    simpa only [r_sampleA2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
