module

public import RKCert.ReviewedNative.SDIRK8BlindFile28Page019

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_n1Vdon : Form:=(minus v_Vd1 (prod lawC (minus (castP [2]) (castP [1])) v_Vd0))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_n1Vdon : check (poly cs) 331 1 r_n1Vdon v_n1Vdon=true:=by decide
def s_n1Vdon (g z : K) : K:=(FiveCardinal.donorRead (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) (2-1))
theorem h_n1Vdon (g z : K) (p : Point cs g z) : val v_n1Vdon g z=((FiveCardinal.donorRead (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) (2-1))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_n1Vdon).symm
  have e : val v_n1Vdon g z=((BlindProducts.DonorGrid.donorBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 1)-((2-1)*(BlindProducts.DonorGrid.donorBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 0))) := by
    simpa only [r_n1Vdon,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_Vd1 g z p,int_val,h_Vd0 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rw [BlindProducts.DonorGrid.donor_from_base])

def r_lambda1 : Form:=(minus (prod lawC ratio1 v_n1Wfix1) v_n1Vfix1)
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_lambda1 : check (poly cs) 600 27 r_lambda1 v_lambda1=true:=by decide
def s_lambda1 (g z : K) : K:=(FiveCardinal.lambda (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 1 (2-1) ((file g z).ratio .first))
theorem h_lambda1 (g z : K) (p : Point cs g z) : val v_lambda1 g z=((FiveCardinal.lambda (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 1 (2-1) ((file g z).ratio .first))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_lambda1).symm
  have e : val v_lambda1 g z=(((val ratio1 g z)*(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 1 (2-1) FiveCardinal.Site.first))-(FiveCardinal.fixedRead (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 1 (2-1) FiveCardinal.Site.first)) := by
    simpa only [r_lambda1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_n1Wfix1 g z p,h_n1Vfix1 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_oL1 : Form:=(together v_n1Vfix0 v_lambda1)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_oL1 : check (poly cs) 250 1 r_oL1 v_oL1=true:=by decide
def s_oL1 (g z : K) : K:=(BlindProducts.DonorGrid.openingL (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) 1)
theorem h_oL1 (g z : K) (p : Point cs g z) : val v_oL1 g z=((BlindProducts.DonorGrid.openingL (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) 1)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_oL1).symm
  have e : val v_oL1 g z=((FiveCardinal.fixedRead (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 1 (2-1) FiveCardinal.Site.zero)+(FiveCardinal.lambda (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 1 (2-1) ((file g z).ratio .first))) := by
    simpa only [r_oL1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_n1Vfix0 g z p,h_lambda1 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_oR1 : Form:=(prod lawC ratio0 v_n1Wfix0)
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_oR1 : check (poly cs) 598 27 r_oR1 v_oL1=true:=by decide
def s_oR1 (g z : K) : K:=(BlindProducts.DonorGrid.openingR (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) 1)
theorem h_oR1 (g z : K) (p : Point cs g z) : val v_oL1 g z=((BlindProducts.DonorGrid.openingR (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) 1)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_oR1).symm
  have e : val v_oL1 g z=((val ratio0 g z)*(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 1 (2-1) FiveCardinal.Site.zero)) := by
    simpa only [r_oR1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_n1Wfix0 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
