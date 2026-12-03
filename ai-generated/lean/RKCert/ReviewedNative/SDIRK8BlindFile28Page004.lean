module

public import RKCert.ReviewedNative.SDIRK8BlindFile28Page003

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_den0 : Form:=(prod lawC di0 (prod lawC (minus (castP [0]) fixed1) (prod lawC (minus (castP [0]) fixed2) (castP [1]))))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_den0 : check (poly cs) 450 54 r_den0 (castP [1])=true:=by decide
def s_den0 (g z : K) : K:=(val di0 g z)*FiveCardinal.Fi (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.zero (FiveCardinal.label (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.zero)
theorem h_den0 (g z : K) (p : Point cs g z) : val (castP [1]) g z=((val di0 g z)*FiveCardinal.Fi (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.zero (FiveCardinal.label (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.zero)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_den0).symm
  have e : val (castP [1]) g z=((val di0 g z)*((0-(BlindProducts.Xrear g (val (DonorChart.Y cs) g z)))*((0-(BlindProducts.Zrear g (val (DonorChart.Y cs) g z)))*1))) := by
    simpa only [r_den0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,h_xr g z p,h_zr g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

theorem e_den0 (g z : K) (p : Point cs g z) : (val di0 g z)*FiveCardinal.Fi (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.zero (FiveCardinal.label (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.zero)=1 :=
  (h_den0 g z p).symm.trans (one_atom g z)

def r_unitRatio1 : Form:=(prod lawC ratio1 ri1)
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_unitRatio1 : check (poly cs) 710 27 r_unitRatio1 (castP [1])=true:=by decide
def s_unitRatio1 (g z : K) : K:=((val ratio1 g z)*(val ri1 g z))
theorem h_unitRatio1 (g z : K) (p : Point cs g z) : val (castP [1]) g z=s_unitRatio1 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_unitRatio1).symm
  simpa only [s_unitRatio1,r_unitRatio1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero] using v

theorem e_unitRatio1 (g z : K) (p : Point cs g z) : ((val ratio1 g z)*(val ri1 g z))=1 :=
  (h_unitRatio1 g z p).symm.trans (one_atom g z)

def r_den1 : Form:=(prod lawC di1 (prod lawC (minus fixed1 (castP [0])) (prod lawC (minus fixed1 fixed2) (castP [1]))))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_den1 : check (poly cs) 489 54 r_den1 (castP [1])=true:=by decide
def s_den1 (g z : K) : K:=(val di1 g z)*FiveCardinal.Fi (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.first (FiveCardinal.label (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.first)
theorem h_den1 (g z : K) (p : Point cs g z) : val (castP [1]) g z=((val di1 g z)*FiveCardinal.Fi (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.first (FiveCardinal.label (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.first)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_den1).symm
  have e : val (castP [1]) g z=((val di1 g z)*(((BlindProducts.Xrear g (val (DonorChart.Y cs) g z))-0)*(((BlindProducts.Xrear g (val (DonorChart.Y cs) g z))-(BlindProducts.Zrear g (val (DonorChart.Y cs) g z)))*1))) := by
    simpa only [r_den1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_xr g z p,int_val,h_zr g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

theorem e_den1 (g z : K) (p : Point cs g z) : (val di1 g z)*FiveCardinal.Fi (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.first (FiveCardinal.label (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.first)=1 :=
  (h_den1 g z p).symm.trans (one_atom g z)

def r_unitRatio2 : Form:=(prod lawC ratio2 ri2)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_unitRatio2 : check (poly cs) 503 27 r_unitRatio2 (castP [1])=true:=by decide
def s_unitRatio2 (g z : K) : K:=((val ratio2 g z)*(val ri2 g z))
theorem h_unitRatio2 (g z : K) (p : Point cs g z) : val (castP [1]) g z=s_unitRatio2 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_unitRatio2).symm
  simpa only [s_unitRatio2,r_unitRatio2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero] using v

theorem e_unitRatio2 (g z : K) (p : Point cs g z) : ((val ratio2 g z)*(val ri2 g z))=1 :=
  (h_unitRatio2 g z p).symm.trans (one_atom g z)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
