module

public import RKCert.ReviewedNative.SDIRK8BlindFile28Page021

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_sampleB1 : Form:=(together BlindBez28.b0 (prod lawC (castP [1]) (together BlindBez28.b1 (prod lawC (castP [1]) (together BlindBez28.b2 (prod lawC (castP [1]) (together BlindBez28.b3 (prod lawC (castP [1]) (together BlindBez28.b4 (prod lawC (castP [1]) (together BlindBez28.b5 (prod lawC (castP [1]) (together BlindBez28.b6 (prod lawC (castP [1]) (castP [0])))))))))))))))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_sampleB1 : check (poly cs) 1648 1 r_sampleB1 v_sampleReflect1=true:=by decide
def s_sampleB1 (g z : K) : K:=(SexticDonorBezout.sextic (BlindBez28.B g z) 1)
theorem h_sampleB1 (g z : K) (p : Point cs g z) : val v_sampleReflect1 g z=((SexticDonorBezout.sextic (BlindBez28.B g z) 1)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_sampleB1).symm
  have e : val v_sampleReflect1 g z=((val BlindBez28.b0 g z)+(1*((val BlindBez28.b1 g z)+(1*((val BlindBez28.b2 g z)+(1*((val BlindBez28.b3 g z)+(1*((val BlindBez28.b4 g z)+(1*((val BlindBez28.b5 g z)+(1*((val BlindBez28.b6 g z)+(1*0)))))))))))))) := by
    simpa only [r_sampleB1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_grid2h : Form:=(prod lawC (minus (minus (minus (castP [1]) G) (prod lawC G (castP [2]))) G) BlindReads28.ivg)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_grid2h : check (poly cs) 89 1 r_grid2h v_grid2h=true:=by decide
def s_grid2h (g _z : K) : K:=((1-g-g*2-g)/g)
theorem h_grid2h (g z : K) (p : Point cs g z) : val v_grid2h g z=(((1-g-g*2-g)/g)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_grid2h).symm
  have e : val v_grid2h g z=((((1-g)-(g*2))-g)*(g⁻¹)) := by
    simpa only [r_grid2h,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,BlindReads28.inv_true g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by simp [div_eq_mul_inv])

def r_grid2u : Form:=(prod lawC (prod lawC (minus (minus (pw lawC v_grid2h 2) (smul (2) v_grid2h)) (castP [1])) (minus v_grid2h v_hx)) (minus v_grid2h v_hz))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_grid2u : check (poly cs) 506 81 r_grid2u v_grid2u=true:=by decide
def s_grid2u (g z : K) : K:=(BlindProducts.donorU g (val (X cs) g z) 2)
theorem h_grid2u (g z : K) (p : Point cs g z) : val v_grid2u g z=((BlindProducts.donorU g (val (X cs) g z) 2)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_grid2u).symm
  have e : val v_grid2u g z=(((((((1-g-g*2-g)/g)^2)-((2:K)*((1-g-g*2-g)/g)))-1)*(((1-g-g*2-g)/g)-(((val (X cs) g z)-g)/g)))*(((1-g-g*2-g)/g)-(((BlindProducts.zThree g (val (X cs) g z))-g)/g))) := by
    simpa only [r_grid2u,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_grid2h g z p,int_val,h_hx g z p,h_hz g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_n2Wfix0 : Form:=(minus (minus v_W0b2 (prod lawC (minus (castP [2]) (castP [2])) v_W0b1)) (prod lawC (castP [2]) (minus v_W0b1 (prod lawC (minus (castP [2]) (castP [2])) v_W0b0))))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_n2Wfix0 : check (poly cs) 312 1 r_n2Wfix0 v_n2Wfix0=true:=by decide
def s_n2Wfix0 (g z : K) : K:=(FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 2 (2-2) FiveCardinal.Site.zero)
theorem h_n2Wfix0 (g z : K) (p : Point cs g z) : val v_n2Wfix0 g z=((FiveCardinal.fixedRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 2 (2-2) FiveCardinal.Site.zero)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_n2Wfix0).symm
  have e : val v_n2Wfix0 g z=(((BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.zero 2)-((2-2)*(BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.zero 1)))-(2*((BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.zero 1)-((2-2)*(BlindProducts.DonorGrid.fixedBase (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) FiveCardinal.Site.zero 0))))) := by
    simpa only [r_n2Wfix0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_W0b2 g z p,int_val,h_W0b1 g z p,h_W0b0 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
