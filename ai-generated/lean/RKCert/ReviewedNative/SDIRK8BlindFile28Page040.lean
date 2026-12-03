module

public import RKCert.ReviewedNative.SDIRK8BlindFile28Page039

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_sampleReflect6 : Form:=(together BlindBez28.a0 (prod lawC (minus (castP [2]) (castP [6])) (together BlindBez28.a1 (prod lawC (minus (castP [2]) (castP [6])) (together BlindBez28.a2 (prod lawC (minus (castP [2]) (castP [6])) (together BlindBez28.a3 (prod lawC (minus (castP [2]) (castP [6])) (together BlindBez28.a4 (prod lawC (minus (castP [2]) (castP [6])) (together BlindBez28.a5 (prod lawC (minus (castP [2]) (castP [6])) (together BlindBez28.a6 (prod lawC (minus (castP [2]) (castP [6])) (castP [0])))))))))))))))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_sampleReflect6 : check (poly cs) 1656 1 r_sampleReflect6 v_sampleReflect6=true:=by decide
def s_sampleReflect6 (g z : K) : K:=(SexticDonorBezout.sextic (BlindBez28.A g z) (2-6))
theorem h_sampleReflect6 (g z : K) (p : Point cs g z) : val v_sampleReflect6 g z=((SexticDonorBezout.sextic (BlindBez28.A g z) (2-6))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_sampleReflect6).symm
  have e : val v_sampleReflect6 g z=((val BlindBez28.a0 g z)+((2-6)*((val BlindBez28.a1 g z)+((2-6)*((val BlindBez28.a2 g z)+((2-6)*((val BlindBez28.a3 g z)+((2-6)*((val BlindBez28.a4 g z)+((2-6)*((val BlindBez28.a5 g z)+((2-6)*((val BlindBez28.a6 g z)+((2-6)*0)))))))))))))) := by
    simpa only [r_sampleReflect6,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_sampleB6 : Form:=(together BlindBez28.b0 (prod lawC (castP [6]) (together BlindBez28.b1 (prod lawC (castP [6]) (together BlindBez28.b2 (prod lawC (castP [6]) (together BlindBez28.b3 (prod lawC (castP [6]) (together BlindBez28.b4 (prod lawC (castP [6]) (together BlindBez28.b5 (prod lawC (castP [6]) (together BlindBez28.b6 (prod lawC (castP [6]) (castP [0])))))))))))))))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_sampleB6 : check (poly cs) 1654 1 r_sampleB6 v_sampleReflect6=true:=by decide
def s_sampleB6 (g z : K) : K:=(SexticDonorBezout.sextic (BlindBez28.B g z) 6)
theorem h_sampleB6 (g z : K) (p : Point cs g z) : val v_sampleReflect6 g z=((SexticDonorBezout.sextic (BlindBez28.B g z) 6)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_sampleB6).symm
  have e : val v_sampleReflect6 g z=((val BlindBez28.b0 g z)+(6*((val BlindBez28.b1 g z)+(6*((val BlindBez28.b2 g z)+(6*((val BlindBez28.b3 g z)+(6*((val BlindBez28.b4 g z)+(6*((val BlindBez28.b5 g z)+(6*((val BlindBez28.b6 g z)+(6*0)))))))))))))) := by
    simpa only [r_sampleB6,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
