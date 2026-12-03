module

public import RKCert.ReviewedNative.SDIRK8BlindFile28Page016

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_sampleRaw0 : Form:=(minus (prod lawC v_nH0 (together v_n0Vdon v_lambda0)) (prod lawC v_grid0u (pw lawC v_n0Wdon 2)))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_sampleRaw0 : check (poly cs) 903 54 r_sampleRaw0 v_sampleRaw0=true:=by decide
def s_sampleRaw0 (g z : K) : K:=(BlindProducts.rawCheck (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) 0)
theorem h_sampleRaw0 (g z : K) (p : Point cs g z) : val v_sampleRaw0 g z=((BlindProducts.rawCheck (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) 0)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_sampleRaw0).symm
  have e : val v_sampleRaw0 g z=(((FiveCardinal.H (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Ksquare g (val (X cs) g z) 0) (BlindProducts.Ksquare g (val (X cs) g z) 1) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 0 (2-0) (BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z)) (file g z).denInv)*((FiveCardinal.donorRead (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) (2-0))+(FiveCardinal.lambda (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 0 (2-0) ((file g z).ratio .first))))-((BlindProducts.donorU g (val (X cs) g z) 0)*((FiveCardinal.donorRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) (2-0))^2))) := by
    simpa only [r_sampleRaw0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_nH0 g z p,h_n0Vdon g z p,h_lambda0 g z p,h_grid0u g z p,h_n0Wdon g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_sampleA0 : Form:=(together BlindBez28.a0 (prod lawC (castP [0]) (together BlindBez28.a1 (prod lawC (castP [0]) (together BlindBez28.a2 (prod lawC (castP [0]) (together BlindBez28.a3 (prod lawC (castP [0]) (together BlindBez28.a4 (prod lawC (castP [0]) (together BlindBez28.a5 (prod lawC (castP [0]) (together BlindBez28.a6 (prod lawC (castP [0]) (castP [0])))))))))))))))
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_sampleA0 : check (poly cs) 1 1 r_sampleA0 v_sampleRaw0=true:=by decide
def s_sampleA0 (g z : K) : K:=(SexticDonorBezout.sextic (BlindBez28.A g z) 0)
theorem h_sampleA0 (g z : K) (p : Point cs g z) : val v_sampleRaw0 g z=((SexticDonorBezout.sextic (BlindBez28.A g z) 0)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_sampleA0).symm
  have e : val v_sampleRaw0 g z=((val BlindBez28.a0 g z)+(0*((val BlindBez28.a1 g z)+(0*((val BlindBez28.a2 g z)+(0*((val BlindBez28.a3 g z)+(0*((val BlindBez28.a4 g z)+(0*((val BlindBez28.a5 g z)+(0*((val BlindBez28.a6 g z)+(0*0)))))))))))))) := by
    simpa only [r_sampleA0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_sampleReflect0 : Form:=(together BlindBez28.a0 (prod lawC (minus (castP [2]) (castP [0])) (together BlindBez28.a1 (prod lawC (minus (castP [2]) (castP [0])) (together BlindBez28.a2 (prod lawC (minus (castP [2]) (castP [0])) (together BlindBez28.a3 (prod lawC (minus (castP [2]) (castP [0])) (together BlindBez28.a4 (prod lawC (minus (castP [2]) (castP [0])) (together BlindBez28.a5 (prod lawC (minus (castP [2]) (castP [0])) (together BlindBez28.a6 (prod lawC (minus (castP [2]) (castP [0])) (castP [0])))))))))))))))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_sampleReflect0 : check (poly cs) 1654 1 r_sampleReflect0 v_sampleReflect0=true:=by decide
def s_sampleReflect0 (g z : K) : K:=(SexticDonorBezout.sextic (BlindBez28.A g z) (2-0))
theorem h_sampleReflect0 (g z : K) (p : Point cs g z) : val v_sampleReflect0 g z=((SexticDonorBezout.sextic (BlindBez28.A g z) (2-0))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_sampleReflect0).symm
  have e : val v_sampleReflect0 g z=((val BlindBez28.a0 g z)+((2-0)*((val BlindBez28.a1 g z)+((2-0)*((val BlindBez28.a2 g z)+((2-0)*((val BlindBez28.a3 g z)+((2-0)*((val BlindBez28.a4 g z)+((2-0)*((val BlindBez28.a5 g z)+((2-0)*((val BlindBez28.a6 g z)+((2-0)*0)))))))))))))) := by
    simpa only [r_sampleReflect0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_sampleB0 : Form:=(together BlindBez28.b0 (prod lawC (castP [0]) (together BlindBez28.b1 (prod lawC (castP [0]) (together BlindBez28.b2 (prod lawC (castP [0]) (together BlindBez28.b3 (prod lawC (castP [0]) (together BlindBez28.b4 (prod lawC (castP [0]) (together BlindBez28.b5 (prod lawC (castP [0]) (together BlindBez28.b6 (prod lawC (castP [0]) (castP [0])))))))))))))))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_sampleB0 : check (poly cs) 1651 1 r_sampleB0 v_sampleReflect0=true:=by decide
def s_sampleB0 (g z : K) : K:=(SexticDonorBezout.sextic (BlindBez28.B g z) 0)
theorem h_sampleB0 (g z : K) (p : Point cs g z) : val v_sampleReflect0 g z=((SexticDonorBezout.sextic (BlindBez28.B g z) 0)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_sampleB0).symm
  have e : val v_sampleReflect0 g z=((val BlindBez28.b0 g z)+(0*((val BlindBez28.b1 g z)+(0*((val BlindBez28.b2 g z)+(0*((val BlindBez28.b3 g z)+(0*((val BlindBez28.b4 g z)+(0*((val BlindBez28.b5 g z)+(0*((val BlindBez28.b6 g z)+(0*0)))))))))))))) := by
    simpa only [r_sampleB0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
