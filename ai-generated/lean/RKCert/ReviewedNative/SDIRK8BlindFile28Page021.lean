module

public import RKCert.ReviewedNative.SDIRK8BlindFile28Page020

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_nH1 : Form:=(together (together (together (prod lawC (prod lawC (prod lawC (castP [1]) (minus (castP [1]) fixed1)) (minus (castP [1]) fixed2)) (minus BlindReads28.sample_sq1 (prod lawC (minus (castP [2]) (castP [1])) BlindReads28.sample_sq0))) (prod lawC (prod lawC (prod lawC rfix0 (prod lawC (minus (castP [1]) fixed1) (prod lawC (minus (castP [1]) fixed2) (castP [1])))) v_n1Wfix0) di0)) (prod lawC (prod lawC (prod lawC rfix1 (prod lawC (minus (castP [1]) (castP [0])) (prod lawC (minus (castP [1]) fixed2) (castP [1])))) v_n1Wfix1) di1)) (prod lawC (prod lawC (prod lawC rfix2 (prod lawC (minus (castP [1]) (castP [0])) (prod lawC (minus (castP [1]) fixed1) (castP [1])))) v_n1Wfix2) di2))
set_option exponentiation.threshold 4096 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_nH1 : check (poly cs) 2192 108 r_nH1 v_nH1=true:=by decide
def s_nH1 (g z : K) : K:=(FiveCardinal.H (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Ksquare g (val (X cs) g z) 0) (BlindProducts.Ksquare g (val (X cs) g z) 1) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 1 (2-1) (BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z)) (file g z).denInv)
theorem h_nH1 (g z : K) (p : Point cs g z) : val v_nH1 g z=((FiveCardinal.H (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Ksquare g (val (X cs) g z) 0) (BlindProducts.Ksquare g (val (X cs) g z) 1) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 1 (2-1) (BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z)) (file g z).denInv)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_nH1).symm
  have e : val v_nH1 g z=((((((1*(1-(BlindProducts.Xrear g (val (DonorChart.Y cs) g z))))*(1-(BlindProducts.Zrear g (val (DonorChart.Y cs) g z))))*((BlindProducts.Ksquare g (val (X cs) g z) 1)-((2-1)*(BlindProducts.Ksquare g (val (X cs) g z) 0))))+((((BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) FiveCardinal.Site.zero)*((1-(BlindProducts.Xrear g (val (DonorChart.Y cs) g z)))*((1-(BlindProducts.Zrear g (val (DonorChart.Y cs) g z)))*1)))*(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 1 (2-1) FiveCardinal.Site.zero))*(val di0 g z)))+((((BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) FiveCardinal.Site.first)*((1-0)*((1-(BlindProducts.Zrear g (val (DonorChart.Y cs) g z)))*1)))*(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 1 (2-1) FiveCardinal.Site.first))*(val di1 g z)))+((((BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) FiveCardinal.Site.second)*((1-0)*((1-(BlindProducts.Xrear g (val (DonorChart.Y cs) g z)))*1)))*(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 1 (2-1) FiveCardinal.Site.second))*(val di2 g z))) := by
    simpa only [r_nH1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,h_xr g z p,h_zr g z p,BlindReads28.h_square1 g z p,BlindReads28.h_square0 g z p,h_fixedScale0 g z p,h_n1Wfix0 g z p,h_fixedScale1 g z p,h_n1Wfix1 g z p,h_fixedScale2 g z p,h_n1Wfix2 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_sampleRaw1 : Form:=(minus (prod lawC v_nH1 (together v_n1Vdon v_lambda1)) (prod lawC v_grid1u (pw lawC v_n1Wdon 2)))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_sampleRaw1 : check (poly cs) 2032 54 r_sampleRaw1 v_sampleRaw1=true:=by decide
def s_sampleRaw1 (g z : K) : K:=(BlindProducts.rawCheck (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) 1)
theorem h_sampleRaw1 (g z : K) (p : Point cs g z) : val v_sampleRaw1 g z=((BlindProducts.rawCheck (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) 1)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_sampleRaw1).symm
  have e : val v_sampleRaw1 g z=(((FiveCardinal.H (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Ksquare g (val (X cs) g z) 0) (BlindProducts.Ksquare g (val (X cs) g z) 1) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 1 (2-1) (BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z)) (file g z).denInv)*((FiveCardinal.donorRead (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) (2-1))+(FiveCardinal.lambda (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 1 (2-1) ((file g z).ratio .first))))-((BlindProducts.donorU g (val (X cs) g z) 1)*((FiveCardinal.donorRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) (2-1))^2))) := by
    simpa only [r_sampleRaw1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_nH1 g z p,h_n1Vdon g z p,h_lambda1 g z p,h_grid1u g z p,h_n1Wdon g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_sampleA1 : Form:=(together BlindBez28.a0 (prod lawC (castP [1]) (together BlindBez28.a1 (prod lawC (castP [1]) (together BlindBez28.a2 (prod lawC (castP [1]) (together BlindBez28.a3 (prod lawC (castP [1]) (together BlindBez28.a4 (prod lawC (castP [1]) (together BlindBez28.a5 (prod lawC (castP [1]) (together BlindBez28.a6 (prod lawC (castP [1]) (castP [0])))))))))))))))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_sampleA1 : check (poly cs) 1648 1 r_sampleA1 v_sampleRaw1=true:=by decide
def s_sampleA1 (g z : K) : K:=(SexticDonorBezout.sextic (BlindBez28.A g z) 1)
theorem h_sampleA1 (g z : K) (p : Point cs g z) : val v_sampleRaw1 g z=((SexticDonorBezout.sextic (BlindBez28.A g z) 1)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_sampleA1).symm
  have e : val v_sampleRaw1 g z=((val BlindBez28.a0 g z)+(1*((val BlindBez28.a1 g z)+(1*((val BlindBez28.a2 g z)+(1*((val BlindBez28.a3 g z)+(1*((val BlindBez28.a4 g z)+(1*((val BlindBez28.a5 g z)+(1*((val BlindBez28.a6 g z)+(1*0)))))))))))))) := by
    simpa only [r_sampleA1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_sampleReflect1 : Form:=(together BlindBez28.a0 (prod lawC (minus (castP [2]) (castP [1])) (together BlindBez28.a1 (prod lawC (minus (castP [2]) (castP [1])) (together BlindBez28.a2 (prod lawC (minus (castP [2]) (castP [1])) (together BlindBez28.a3 (prod lawC (minus (castP [2]) (castP [1])) (together BlindBez28.a4 (prod lawC (minus (castP [2]) (castP [1])) (together BlindBez28.a5 (prod lawC (minus (castP [2]) (castP [1])) (together BlindBez28.a6 (prod lawC (minus (castP [2]) (castP [1])) (castP [0])))))))))))))))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_sampleReflect1 : check (poly cs) 1652 1 r_sampleReflect1 v_sampleReflect1=true:=by decide
def s_sampleReflect1 (g z : K) : K:=(SexticDonorBezout.sextic (BlindBez28.A g z) (2-1))
theorem h_sampleReflect1 (g z : K) (p : Point cs g z) : val v_sampleReflect1 g z=((SexticDonorBezout.sextic (BlindBez28.A g z) (2-1))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_sampleReflect1).symm
  have e : val v_sampleReflect1 g z=((val BlindBez28.a0 g z)+((2-1)*((val BlindBez28.a1 g z)+((2-1)*((val BlindBez28.a2 g z)+((2-1)*((val BlindBez28.a3 g z)+((2-1)*((val BlindBez28.a4 g z)+((2-1)*((val BlindBez28.a5 g z)+((2-1)*((val BlindBez28.a6 g z)+((2-1)*0)))))))))))))) := by
    simpa only [r_sampleReflect1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
