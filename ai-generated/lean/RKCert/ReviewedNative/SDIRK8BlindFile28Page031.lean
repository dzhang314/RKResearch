module

public import RKCert.ReviewedNative.SDIRK8BlindFile28Page030

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_n4Wfix2 : Form:=(minus (minus v_W2b2 (prod lawC (minus (castP [2]) (castP [4])) v_W2b1)) (prod lawC (castP [4]) (minus v_W2b1 (prod lawC (minus (castP [2]) (castP [4])) v_W2b0))))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_n4Wfix2 : check (poly cs) 314 1 r_n4Wfix2 v_n4Wfix2=true:=by decide
def s_n4Wfix2 (g z : K) : K:=(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 4 (2-4) FiveCardinal.Site.second)
theorem h_n4Wfix2 (g z : K) (p : Point cs g z) : val v_n4Wfix2 g z=((FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 4 (2-4) FiveCardinal.Site.second)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_n4Wfix2).symm
  have e : val v_n4Wfix2 g z=(((BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.second 2)-((2-4)*(BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.second 1)))-(4*((BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.second 1)-((2-4)*(BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.second 0))))) := by
    simpa only [r_n4Wfix2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_W2b2 g z p,int_val,h_W2b1 g z p,h_W2b0 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_n4Wdon : Form:=(minus v_Wd1 (prod lawC (minus (castP [2]) (castP [4])) v_Wd0))
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_n4Wdon : check (poly cs) 233 1 r_n4Wdon v_n4Wdon=true:=by decide
def s_n4Wdon (g z : K) : K:=(FiveCardinal.donorRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) (2-4))
theorem h_n4Wdon (g z : K) (p : Point cs g z) : val v_n4Wdon g z=((FiveCardinal.donorRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) (2-4))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_n4Wdon).symm
  have e : val v_n4Wdon g z=((BlindProducts.DonorGrid.donorBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 1)-((2-4)*(BlindProducts.DonorGrid.donorBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 0))) := by
    simpa only [r_n4Wdon,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_Wd1 g z p,int_val,h_Wd0 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rw [BlindProducts.DonorGrid.donor_from_base])

def r_n4Vfix1 : Form:=(minus (minus v_V1b2 (prod lawC (minus (castP [2]) (castP [4])) v_V1b1)) (prod lawC (castP [4]) (minus v_V1b1 (prod lawC (minus (castP [2]) (castP [4])) v_V1b0))))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_n4Vfix1 : check (poly cs) 476 1 r_n4Vfix1 v_n4Vfix1=true:=by decide
def s_n4Vfix1 (g z : K) : K:=(FiveCardinal.fixedRead (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 4 (2-4) FiveCardinal.Site.first)
theorem h_n4Vfix1 (g z : K) (p : Point cs g z) : val v_n4Vfix1 g z=((FiveCardinal.fixedRead (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 4 (2-4) FiveCardinal.Site.first)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_n4Vfix1).symm
  have e : val v_n4Vfix1 g z=(((BlindProducts.DonorGrid.fixedBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.first 2)-((2-4)*(BlindProducts.DonorGrid.fixedBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.first 1)))-(4*((BlindProducts.DonorGrid.fixedBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.first 1)-((2-4)*(BlindProducts.DonorGrid.fixedBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.first 0))))) := by
    simpa only [r_n4Vfix1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_V1b2 g z p,int_val,h_V1b1 g z p,h_V1b0 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_n4Vdon : Form:=(minus v_Vd1 (prod lawC (minus (castP [2]) (castP [4])) v_Vd0))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_n4Vdon : check (poly cs) 330 1 r_n4Vdon v_n4Vdon=true:=by decide
def s_n4Vdon (g z : K) : K:=(FiveCardinal.donorRead (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) (2-4))
theorem h_n4Vdon (g z : K) (p : Point cs g z) : val v_n4Vdon g z=((FiveCardinal.donorRead (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) (2-4))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_n4Vdon).symm
  have e : val v_n4Vdon g z=((BlindProducts.DonorGrid.donorBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 1)-((2-4)*(BlindProducts.DonorGrid.donorBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 0))) := by
    simpa only [r_n4Vdon,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_Vd1 g z p,int_val,h_Vd0 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rw [BlindProducts.DonorGrid.donor_from_base])

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
