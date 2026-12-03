module

public import RKCert.ReviewedNative.SDIRK8BlindBez28Page000

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindBez28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_bez2 : Form:=(together (together (together (together (together (prod lawC a2 l0) (prod lawC a1 l1)) (prod lawC a0 l2)) (prod lawC b2 r0)) (prod lawC b1 r1)) (prod lawC b0 r2))
set_option exponentiation.threshold 8192 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bez2 : check (poly cs) 7676 27 r_bez2 (castP [0])=true:=by decide
def s_bez2 (g z : K) : K:=(((((((val a2 g z)*(val l0 g z))+((val a1 g z)*(val l1 g z)))+((val a0 g z)*(val l2 g z)))+((val b2 g z)*(val r0 g z)))+((val b1 g z)*(val r1 g z)))+((val b0 g z)*(val r2 g z)))
theorem h_bez2 (g z : K) (p : Point cs g z) : val (castP [0]) g z=s_bez2 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bez2).symm
  simpa only [s_bez2,r_bez2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero] using v

def r_bez3 : Form:=(together (together (together (together (together (together (together (prod lawC a3 l0) (prod lawC a2 l1)) (prod lawC a1 l2)) (prod lawC a0 l3)) (prod lawC b3 r0)) (prod lawC b2 r1)) (prod lawC b1 r2)) (prod lawC b0 r3))
set_option exponentiation.threshold 8192 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bez3 : check (poly cs) 7673 27 r_bez3 (castP [0])=true:=by decide
def s_bez3 (g z : K) : K:=(((((((((val a3 g z)*(val l0 g z))+((val a2 g z)*(val l1 g z)))+((val a1 g z)*(val l2 g z)))+((val a0 g z)*(val l3 g z)))+((val b3 g z)*(val r0 g z)))+((val b2 g z)*(val r1 g z)))+((val b1 g z)*(val r2 g z)))+((val b0 g z)*(val r3 g z)))
theorem h_bez3 (g z : K) (p : Point cs g z) : val (castP [0]) g z=s_bez3 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bez3).symm
  simpa only [s_bez3,r_bez3,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindBez28
