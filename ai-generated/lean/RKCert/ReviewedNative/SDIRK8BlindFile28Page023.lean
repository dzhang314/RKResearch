module

public import RKCert.ReviewedNative.SDIRK8BlindFile28Page022

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_n2Wfix1 : Form:=(minus (minus v_W1b2 (prod lawC (minus (castP [2]) (castP [2])) v_W1b1)) (prod lawC (castP [2]) (minus v_W1b1 (prod lawC (minus (castP [2]) (castP [2])) v_W1b0))))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_n2Wfix1 : check (poly cs) 312 1 r_n2Wfix1 v_n2Wfix1=true:=by decide
def s_n2Wfix1 (g z : K) : K:=(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 2 (2-2) FiveCardinal.Site.first)
theorem h_n2Wfix1 (g z : K) (p : Point cs g z) : val v_n2Wfix1 g z=((FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 2 (2-2) FiveCardinal.Site.first)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_n2Wfix1).symm
  have e : val v_n2Wfix1 g z=(((BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.first 2)-((2-2)*(BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.first 1)))-(2*((BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.first 1)-((2-2)*(BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.first 0))))) := by
    simpa only [r_n2Wfix1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_W1b2 g z p,int_val,h_W1b1 g z p,h_W1b0 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_n2Wfix2 : Form:=(minus (minus v_W2b2 (prod lawC (minus (castP [2]) (castP [2])) v_W2b1)) (prod lawC (castP [2]) (minus v_W2b1 (prod lawC (minus (castP [2]) (castP [2])) v_W2b0))))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_n2Wfix2 : check (poly cs) 311 1 r_n2Wfix2 v_n2Wfix2=true:=by decide
def s_n2Wfix2 (g z : K) : K:=(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 2 (2-2) FiveCardinal.Site.second)
theorem h_n2Wfix2 (g z : K) (p : Point cs g z) : val v_n2Wfix2 g z=((FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 2 (2-2) FiveCardinal.Site.second)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_n2Wfix2).symm
  have e : val v_n2Wfix2 g z=(((BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.second 2)-((2-2)*(BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.second 1)))-(2*((BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.second 1)-((2-2)*(BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.second 0))))) := by
    simpa only [r_n2Wfix2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_W2b2 g z p,int_val,h_W2b1 g z p,h_W2b0 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_n2Wdon : Form:=(minus v_Wd1 (prod lawC (minus (castP [2]) (castP [2])) v_Wd0))
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_n2Wdon : check (poly cs) 231 1 r_n2Wdon v_n2Wdon=true:=by decide
def s_n2Wdon (g z : K) : K:=(FiveCardinal.donorRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) (2-2))
theorem h_n2Wdon (g z : K) (p : Point cs g z) : val v_n2Wdon g z=((FiveCardinal.donorRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) (2-2))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_n2Wdon).symm
  have e : val v_n2Wdon g z=((BlindProducts.DonorGrid.donorBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 1)-((2-2)*(BlindProducts.DonorGrid.donorBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 0))) := by
    simpa only [r_n2Wdon,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_Wd1 g z p,int_val,h_Wd0 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rw [BlindProducts.DonorGrid.donor_from_base])

def r_n2Vfix0 : Form:=(minus (minus v_V0b2 (prod lawC (minus (castP [2]) (castP [2])) v_V0b1)) (prod lawC (castP [2]) (minus v_V0b1 (prod lawC (minus (castP [2]) (castP [2])) v_V0b0))))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_n2Vfix0 : check (poly cs) 468 1 r_n2Vfix0 v_n2Vfix0=true:=by decide
def s_n2Vfix0 (g z : K) : K:=(FiveCardinal.fixedRead (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 2 (2-2) FiveCardinal.Site.zero)
theorem h_n2Vfix0 (g z : K) (p : Point cs g z) : val v_n2Vfix0 g z=((FiveCardinal.fixedRead (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 2 (2-2) FiveCardinal.Site.zero)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_n2Vfix0).symm
  have e : val v_n2Vfix0 g z=(((BlindProducts.DonorGrid.fixedBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.zero 2)-((2-2)*(BlindProducts.DonorGrid.fixedBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.zero 1)))-(2*((BlindProducts.DonorGrid.fixedBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.zero 1)-((2-2)*(BlindProducts.DonorGrid.fixedBase (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.zero 0))))) := by
    simpa only [r_n2Vfix0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_V0b2 g z p,int_val,h_V0b1 g z p,h_V0b0 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
