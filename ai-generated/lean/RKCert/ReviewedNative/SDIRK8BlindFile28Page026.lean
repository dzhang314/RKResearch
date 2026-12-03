module

public import RKCert.ReviewedNative.SDIRK8BlindFile28Page025

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_sampleReflect2 : Form:=(together BlindBez28.a0 (prod lawC (minus (castP [2]) (castP [2])) (together BlindBez28.a1 (prod lawC (minus (castP [2]) (castP [2])) (together BlindBez28.a2 (prod lawC (minus (castP [2]) (castP [2])) (together BlindBez28.a3 (prod lawC (minus (castP [2]) (castP [2])) (together BlindBez28.a4 (prod lawC (minus (castP [2]) (castP [2])) (together BlindBez28.a5 (prod lawC (minus (castP [2]) (castP [2])) (together BlindBez28.a6 (prod lawC (minus (castP [2]) (castP [2])) (castP [0])))))))))))))))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_sampleReflect2 : check (poly cs) 894 1 r_sampleReflect2 v_sampleReflect2=true:=by decide
def s_sampleReflect2 (g z : K) : K:=(SexticDonorBezout.sextic (BlindBez28.A g z) (2-2))
theorem h_sampleReflect2 (g z : K) (p : Point cs g z) : val v_sampleReflect2 g z=((SexticDonorBezout.sextic (BlindBez28.A g z) (2-2))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_sampleReflect2).symm
  have e : val v_sampleReflect2 g z=((val BlindBez28.a0 g z)+((2-2)*((val BlindBez28.a1 g z)+((2-2)*((val BlindBez28.a2 g z)+((2-2)*((val BlindBez28.a3 g z)+((2-2)*((val BlindBez28.a4 g z)+((2-2)*((val BlindBez28.a5 g z)+((2-2)*((val BlindBez28.a6 g z)+((2-2)*0)))))))))))))) := by
    simpa only [r_sampleReflect2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_sampleB2 : Form:=(together BlindBez28.b0 (prod lawC (castP [2]) (together BlindBez28.b1 (prod lawC (castP [2]) (together BlindBez28.b2 (prod lawC (castP [2]) (together BlindBez28.b3 (prod lawC (castP [2]) (together BlindBez28.b4 (prod lawC (castP [2]) (together BlindBez28.b5 (prod lawC (castP [2]) (together BlindBez28.b6 (prod lawC (castP [2]) (castP [0])))))))))))))))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_sampleB2 : check (poly cs) 891 1 r_sampleB2 v_sampleReflect2=true:=by decide
def s_sampleB2 (g z : K) : K:=(SexticDonorBezout.sextic (BlindBez28.B g z) 2)
theorem h_sampleB2 (g z : K) (p : Point cs g z) : val v_sampleReflect2 g z=((SexticDonorBezout.sextic (BlindBez28.B g z) 2)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_sampleB2).symm
  have e : val v_sampleReflect2 g z=((val BlindBez28.b0 g z)+(2*((val BlindBez28.b1 g z)+(2*((val BlindBez28.b2 g z)+(2*((val BlindBez28.b3 g z)+(2*((val BlindBez28.b4 g z)+(2*((val BlindBez28.b5 g z)+(2*((val BlindBez28.b6 g z)+(2*0)))))))))))))) := by
    simpa only [r_sampleB2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_grid3h : Form:=(prod lawC (minus (minus (minus (castP [1]) G) (prod lawC G (castP [3]))) G) BlindReads28.ivg)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_grid3h : check (poly cs) 89 1 r_grid3h v_grid3h=true:=by decide
def s_grid3h (g _z : K) : K:=((1-g-g*3-g)/g)
theorem h_grid3h (g z : K) (p : Point cs g z) : val v_grid3h g z=(((1-g-g*3-g)/g)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_grid3h).symm
  have e : val v_grid3h g z=((((1-g)-(g*3))-g)*(g⁻¹)) := by
    simpa only [r_grid3h,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,BlindReads28.inv_true g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by simp [div_eq_mul_inv])

def r_grid3u : Form:=(prod lawC (prod lawC (minus (minus (pw lawC v_grid3h 2) (smul (2) v_grid3h)) (castP [1])) (minus v_grid3h v_hx)) (minus v_grid3h v_hz))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_grid3u : check (poly cs) 506 81 r_grid3u v_grid3u=true:=by decide
def s_grid3u (g z : K) : K:=(BlindProducts.donorU g (val (X cs) g z) 3)
theorem h_grid3u (g z : K) (p : Point cs g z) : val v_grid3u g z=((BlindProducts.donorU g (val (X cs) g z) 3)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_grid3u).symm
  have e : val v_grid3u g z=(((((((1-g-g*3-g)/g)^2)-((2:K)*((1-g-g*3-g)/g)))-1)*(((1-g-g*3-g)/g)-(((val (X cs) g z)-g)/g)))*(((1-g-g*3-g)/g)-(((BlindProducts.zThree g (val (X cs) g z))-g)/g))) := by
    simpa only [r_grid3u,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_grid3h g z p,int_val,h_hx g z p,h_hz g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
