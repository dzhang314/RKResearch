module

public import RKCert.ReviewedNative.SDIRK8BlindFile7Page032

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile7
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_sampleReflect4 : Form:=(together BlindBez7.a0 (prod lawC (minus (castP [2]) (castP [4])) (together BlindBez7.a1 (prod lawC (minus (castP [2]) (castP [4])) (together BlindBez7.a2 (prod lawC (minus (castP [2]) (castP [4])) (together BlindBez7.a3 (prod lawC (minus (castP [2]) (castP [4])) (together BlindBez7.a4 (prod lawC (minus (castP [2]) (castP [4])) (together BlindBez7.a5 (prod lawC (minus (castP [2]) (castP [4])) (together BlindBez7.a6 (prod lawC (minus (castP [2]) (castP [4])) (castP [0])))))))))))))))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_sampleReflect4 : check (poly cs) 1346 1 r_sampleReflect4 v_sampleReflect4=true:=by decide
def s_sampleReflect4 (g z : K) : K:=(SexticDonorBezout.sextic (BlindBez7.A g z) (2-4))
theorem h_sampleReflect4 (g z : K) (p : Point cs g z) : val v_sampleReflect4 g z=((SexticDonorBezout.sextic (BlindBez7.A g z) (2-4))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_sampleReflect4).symm
  have e : val v_sampleReflect4 g z=((val BlindBez7.a0 g z)+((2-4)*((val BlindBez7.a1 g z)+((2-4)*((val BlindBez7.a2 g z)+((2-4)*((val BlindBez7.a3 g z)+((2-4)*((val BlindBez7.a4 g z)+((2-4)*((val BlindBez7.a5 g z)+((2-4)*((val BlindBez7.a6 g z)+((2-4)*0)))))))))))))) := by
    simpa only [r_sampleReflect4,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_sampleB4 : Form:=(together BlindBez7.b0 (prod lawC (castP [4]) (together BlindBez7.b1 (prod lawC (castP [4]) (together BlindBez7.b2 (prod lawC (castP [4]) (together BlindBez7.b3 (prod lawC (castP [4]) (together BlindBez7.b4 (prod lawC (castP [4]) (together BlindBez7.b5 (prod lawC (castP [4]) (together BlindBez7.b6 (prod lawC (castP [4]) (castP [0])))))))))))))))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_sampleB4 : check (poly cs) 1344 1 r_sampleB4 v_sampleReflect4=true:=by decide
def s_sampleB4 (g z : K) : K:=(SexticDonorBezout.sextic (BlindBez7.B g z) 4)
theorem h_sampleB4 (g z : K) (p : Point cs g z) : val v_sampleReflect4 g z=((SexticDonorBezout.sextic (BlindBez7.B g z) 4)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_sampleB4).symm
  have e : val v_sampleReflect4 g z=((val BlindBez7.b0 g z)+(4*((val BlindBez7.b1 g z)+(4*((val BlindBez7.b2 g z)+(4*((val BlindBez7.b3 g z)+(4*((val BlindBez7.b4 g z)+(4*((val BlindBez7.b5 g z)+(4*((val BlindBez7.b6 g z)+(4*0)))))))))))))) := by
    simpa only [r_sampleB4,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_grid5h : Form:=(prod lawC (minus (minus (minus (castP [1]) G) (prod lawC G (castP [5]))) G) BlindReads7.ivg)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_grid5h : check (poly cs) 62 1 r_grid5h v_grid5h=true:=by decide
def s_grid5h (g _z : K) : K:=((1-g-g*5-g)/g)
theorem h_grid5h (g z : K) (p : Point cs g z) : val v_grid5h g z=(((1-g-g*5-g)/g)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_grid5h).symm
  have e : val v_grid5h g z=((((1-g)-(g*5))-g)*(g⁻¹)) := by
    simpa only [r_grid5h,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,BlindReads7.inv_true g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by simp [div_eq_mul_inv])

def r_grid5u : Form:=(prod lawC (prod lawC (minus (minus (pw lawC v_grid5h 2) (smul (2) v_grid5h)) (castP [1])) (minus v_grid5h v_hx)) (minus v_grid5h v_hz))
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_grid5u : check (poly cs) 174 24 r_grid5u v_grid5u=true:=by decide
def s_grid5u (g z : K) : K:=(BlindProducts.donorU g (val (X cs) g z) 5)
theorem h_grid5u (g z : K) (p : Point cs g z) : val v_grid5u g z=((BlindProducts.donorU g (val (X cs) g z) 5)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_grid5u).symm
  have e : val v_grid5u g z=(((((((1-g-g*5-g)/g)^2)-((2:K)*((1-g-g*5-g)/g)))-1)*(((1-g-g*5-g)/g)-(((val (X cs) g z)-g)/g)))*(((1-g-g*5-g)/g)-(((BlindProducts.zThree g (val (X cs) g z))-g)/g))) := by
    simpa only [r_grid5u,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_grid5h g z p,int_val,h_hx g z p,h_hz g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile7
