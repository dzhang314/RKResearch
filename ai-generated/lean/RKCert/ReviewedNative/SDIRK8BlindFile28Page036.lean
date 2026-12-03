module

public import RKCert.ReviewedNative.SDIRK8BlindFile28Page035

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_sampleRaw5 : Form:=(minus (prod lawC v_nH5 (together v_n5Vdon v_lambda5)) (prod lawC v_grid5u (pw lawC v_n5Wdon 2)))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_sampleRaw5 : check (poly cs) 2017 54 r_sampleRaw5 v_sampleRaw5=true:=by decide
def s_sampleRaw5 (g z : K) : K:=(BlindProducts.rawCheck (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) 5)
theorem h_sampleRaw5 (g z : K) (p : Point cs g z) : val v_sampleRaw5 g z=((BlindProducts.rawCheck (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) 5)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_sampleRaw5).symm
  have e : val v_sampleRaw5 g z=(((FiveCardinal.H (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Ksquare g (val (X cs) g z) 0) (BlindProducts.Ksquare g (val (X cs) g z) 1) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 5 (2-5) (BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z)) (file g z).denInv)*((FiveCardinal.donorRead (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) (2-5))+(FiveCardinal.lambda (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 5 (2-5) ((file g z).ratio .first))))-((BlindProducts.donorU g (val (X cs) g z) 5)*((FiveCardinal.donorRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) (2-5))^2))) := by
    simpa only [r_sampleRaw5,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_nH5 g z p,h_n5Vdon g z p,h_lambda5 g z p,h_grid5u g z p,h_n5Wdon g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_sampleA5 : Form:=(together BlindBez28.a0 (prod lawC (castP [5]) (together BlindBez28.a1 (prod lawC (castP [5]) (together BlindBez28.a2 (prod lawC (castP [5]) (together BlindBez28.a3 (prod lawC (castP [5]) (together BlindBez28.a4 (prod lawC (castP [5]) (together BlindBez28.a5 (prod lawC (castP [5]) (together BlindBez28.a6 (prod lawC (castP [5]) (castP [0])))))))))))))))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_sampleA5 : check (poly cs) 1651 1 r_sampleA5 v_sampleRaw5=true:=by decide
def s_sampleA5 (g z : K) : K:=(SexticDonorBezout.sextic (BlindBez28.A g z) 5)
theorem h_sampleA5 (g z : K) (p : Point cs g z) : val v_sampleRaw5 g z=((SexticDonorBezout.sextic (BlindBez28.A g z) 5)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_sampleA5).symm
  have e : val v_sampleRaw5 g z=((val BlindBez28.a0 g z)+(5*((val BlindBez28.a1 g z)+(5*((val BlindBez28.a2 g z)+(5*((val BlindBez28.a3 g z)+(5*((val BlindBez28.a4 g z)+(5*((val BlindBez28.a5 g z)+(5*((val BlindBez28.a6 g z)+(5*0)))))))))))))) := by
    simpa only [r_sampleA5,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_sampleReflect5 : Form:=(together BlindBez28.a0 (prod lawC (minus (castP [2]) (castP [5])) (together BlindBez28.a1 (prod lawC (minus (castP [2]) (castP [5])) (together BlindBez28.a2 (prod lawC (minus (castP [2]) (castP [5])) (together BlindBez28.a3 (prod lawC (minus (castP [2]) (castP [5])) (together BlindBez28.a4 (prod lawC (minus (castP [2]) (castP [5])) (together BlindBez28.a5 (prod lawC (minus (castP [2]) (castP [5])) (together BlindBez28.a6 (prod lawC (minus (castP [2]) (castP [5])) (castP [0])))))))))))))))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_sampleReflect5 : check (poly cs) 1658 1 r_sampleReflect5 v_sampleReflect5=true:=by decide
def s_sampleReflect5 (g z : K) : K:=(SexticDonorBezout.sextic (BlindBez28.A g z) (2-5))
theorem h_sampleReflect5 (g z : K) (p : Point cs g z) : val v_sampleReflect5 g z=((SexticDonorBezout.sextic (BlindBez28.A g z) (2-5))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_sampleReflect5).symm
  have e : val v_sampleReflect5 g z=((val BlindBez28.a0 g z)+((2-5)*((val BlindBez28.a1 g z)+((2-5)*((val BlindBez28.a2 g z)+((2-5)*((val BlindBez28.a3 g z)+((2-5)*((val BlindBez28.a4 g z)+((2-5)*((val BlindBez28.a5 g z)+((2-5)*((val BlindBez28.a6 g z)+((2-5)*0)))))))))))))) := by
    simpa only [r_sampleReflect5,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_sampleB5 : Form:=(together BlindBez28.b0 (prod lawC (castP [5]) (together BlindBez28.b1 (prod lawC (castP [5]) (together BlindBez28.b2 (prod lawC (castP [5]) (together BlindBez28.b3 (prod lawC (castP [5]) (together BlindBez28.b4 (prod lawC (castP [5]) (together BlindBez28.b5 (prod lawC (castP [5]) (together BlindBez28.b6 (prod lawC (castP [5]) (castP [0])))))))))))))))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_sampleB5 : check (poly cs) 1655 1 r_sampleB5 v_sampleReflect5=true:=by decide
def s_sampleB5 (g z : K) : K:=(SexticDonorBezout.sextic (BlindBez28.B g z) 5)
theorem h_sampleB5 (g z : K) (p : Point cs g z) : val v_sampleReflect5 g z=((SexticDonorBezout.sextic (BlindBez28.B g z) 5)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_sampleB5).symm
  have e : val v_sampleReflect5 g z=((val BlindBez28.b0 g z)+(5*((val BlindBez28.b1 g z)+(5*((val BlindBez28.b2 g z)+(5*((val BlindBez28.b3 g z)+(5*((val BlindBez28.b4 g z)+(5*((val BlindBez28.b5 g z)+(5*((val BlindBez28.b6 g z)+(5*0)))))))))))))) := by
    simpa only [r_sampleB5,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
