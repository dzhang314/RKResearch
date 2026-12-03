module

public import RKCert.ReviewedNative.SDIRK8BlindBez28Data

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindBez28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_bez0 : Form:=(together (prod lawC a0 l0) (prod lawC b0 r0))
set_option exponentiation.threshold 8192 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bez0 : check (poly cs) 7656 27 r_bez0 (castP [1])=true:=by decide
def s_bez0 (g z : K) : K:=(((val a0 g z)*(val l0 g z))+((val b0 g z)*(val r0 g z)))
theorem h_bez0 (g z : K) (p : Point cs g z) : val (castP [1]) g z=s_bez0 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bez0).symm
  simpa only [s_bez0,r_bez0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero] using v

def r_bez1 : Form:=(together (together (together (prod lawC a1 l0) (prod lawC a0 l1)) (prod lawC b1 r0)) (prod lawC b0 r1))
set_option exponentiation.threshold 8192 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bez1 : check (poly cs) 7672 27 r_bez1 (castP [0])=true:=by decide
def s_bez1 (g z : K) : K:=(((((val a1 g z)*(val l0 g z))+((val a0 g z)*(val l1 g z)))+((val b1 g z)*(val r0 g z)))+((val b0 g z)*(val r1 g z)))
theorem h_bez1 (g z : K) (p : Point cs g z) : val (castP [0]) g z=s_bez1 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bez1).symm
  simpa only [s_bez1,r_bez1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindBez28
