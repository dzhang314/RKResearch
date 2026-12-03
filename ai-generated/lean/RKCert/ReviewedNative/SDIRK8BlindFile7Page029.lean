module

public import RKCert.ReviewedNative.SDIRK8BlindFile7Page028

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile7
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_sampleRaw3 : Form:=(minus (prod lawC v_nH3 (together v_n3Vdon v_lambda3)) (prod lawC v_grid3u (pw lawC v_n3Wdon 2)))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_sampleRaw3 : check (poly cs) 1405 24 r_sampleRaw3 v_sampleRaw3=true:=by decide
def s_sampleRaw3 (g z : K) : K:=(BlindProducts.rawCheck (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) 3)
theorem h_sampleRaw3 (g z : K) (p : Point cs g z) : val v_sampleRaw3 g z=((BlindProducts.rawCheck (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) 3)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_sampleRaw3).symm
  have e : val v_sampleRaw3 g z=(((FiveCardinal.H (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Ksquare g (val (X cs) g z) 0) (BlindProducts.Ksquare g (val (X cs) g z) 1) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 3 (2-3) (BlindProducts.fixedScale (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z)) (file g z).denInv)*((FiveCardinal.donorRead (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) (2-3))+(FiveCardinal.lambda (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.VR g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) 3 (2-3) ((file g z).ratio .first))))-((BlindProducts.donorU g (val (X cs) g z) 3)*((FiveCardinal.donorRead (BlindProducts.Wread g (val (X cs) g z)) (BlindProducts.Xrear g (val (DonorChart.Y cs) g z)) (BlindProducts.Zrear g (val (DonorChart.Y cs) g z)) (2-3))^2))) := by
    simpa only [r_sampleRaw3,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_nH3 g z p,h_n3Vdon g z p,h_lambda3 g z p,h_grid3u g z p,h_n3Wdon g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_sampleA3 : Form:=(together BlindBez7.a0 (prod lawC (castP [3]) (together BlindBez7.a1 (prod lawC (castP [3]) (together BlindBez7.a2 (prod lawC (castP [3]) (together BlindBez7.a3 (prod lawC (castP [3]) (together BlindBez7.a4 (prod lawC (castP [3]) (together BlindBez7.a5 (prod lawC (castP [3]) (together BlindBez7.a6 (prod lawC (castP [3]) (castP [0])))))))))))))))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_sampleA3 : check (poly cs) 1338 1 r_sampleA3 v_sampleRaw3=true:=by decide
def s_sampleA3 (g z : K) : K:=(SexticDonorBezout.sextic (BlindBez7.A g z) 3)
theorem h_sampleA3 (g z : K) (p : Point cs g z) : val v_sampleRaw3 g z=((SexticDonorBezout.sextic (BlindBez7.A g z) 3)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_sampleA3).symm
  have e : val v_sampleRaw3 g z=((val BlindBez7.a0 g z)+(3*((val BlindBez7.a1 g z)+(3*((val BlindBez7.a2 g z)+(3*((val BlindBez7.a3 g z)+(3*((val BlindBez7.a4 g z)+(3*((val BlindBez7.a5 g z)+(3*((val BlindBez7.a6 g z)+(3*0)))))))))))))) := by
    simpa only [r_sampleA3,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_sampleReflect3 : Form:=(together BlindBez7.a0 (prod lawC (minus (castP [2]) (castP [3])) (together BlindBez7.a1 (prod lawC (minus (castP [2]) (castP [3])) (together BlindBez7.a2 (prod lawC (minus (castP [2]) (castP [3])) (together BlindBez7.a3 (prod lawC (minus (castP [2]) (castP [3])) (together BlindBez7.a4 (prod lawC (minus (castP [2]) (castP [3])) (together BlindBez7.a5 (prod lawC (minus (castP [2]) (castP [3])) (together BlindBez7.a6 (prod lawC (minus (castP [2]) (castP [3])) (castP [0])))))))))))))))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_sampleReflect3 : check (poly cs) 1341 1 r_sampleReflect3 v_sampleReflect3=true:=by decide
def s_sampleReflect3 (g z : K) : K:=(SexticDonorBezout.sextic (BlindBez7.A g z) (2-3))
theorem h_sampleReflect3 (g z : K) (p : Point cs g z) : val v_sampleReflect3 g z=((SexticDonorBezout.sextic (BlindBez7.A g z) (2-3))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_sampleReflect3).symm
  have e : val v_sampleReflect3 g z=((val BlindBez7.a0 g z)+((2-3)*((val BlindBez7.a1 g z)+((2-3)*((val BlindBez7.a2 g z)+((2-3)*((val BlindBez7.a3 g z)+((2-3)*((val BlindBez7.a4 g z)+((2-3)*((val BlindBez7.a5 g z)+((2-3)*((val BlindBez7.a6 g z)+((2-3)*0)))))))))))))) := by
    simpa only [r_sampleReflect3,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_sampleB3 : Form:=(together BlindBez7.b0 (prod lawC (castP [3]) (together BlindBez7.b1 (prod lawC (castP [3]) (together BlindBez7.b2 (prod lawC (castP [3]) (together BlindBez7.b3 (prod lawC (castP [3]) (together BlindBez7.b4 (prod lawC (castP [3]) (together BlindBez7.b5 (prod lawC (castP [3]) (together BlindBez7.b6 (prod lawC (castP [3]) (castP [0])))))))))))))))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_sampleB3 : check (poly cs) 1339 1 r_sampleB3 v_sampleReflect3=true:=by decide
def s_sampleB3 (g z : K) : K:=(SexticDonorBezout.sextic (BlindBez7.B g z) 3)
theorem h_sampleB3 (g z : K) (p : Point cs g z) : val v_sampleReflect3 g z=((SexticDonorBezout.sextic (BlindBez7.B g z) 3)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_sampleB3).symm
  have e : val v_sampleReflect3 g z=((val BlindBez7.b0 g z)+(3*((val BlindBez7.b1 g z)+(3*((val BlindBez7.b2 g z)+(3*((val BlindBez7.b3 g z)+(3*((val BlindBez7.b4 g z)+(3*((val BlindBez7.b5 g z)+(3*((val BlindBez7.b6 g z)+(3*0)))))))))))))) := by
    simpa only [r_sampleB3,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile7
