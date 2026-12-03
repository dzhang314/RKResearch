module

public import RKCert.ReviewedNative.SDIRK8BlindBez28Page001

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindBez28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_bez4 : Form:=(together (together (together (together (together (together (together (together (together (prod lawC a4 l0) (prod lawC a3 l1)) (prod lawC a2 l2)) (prod lawC a1 l3)) (prod lawC a0 l4)) (prod lawC b4 r0)) (prod lawC b3 r1)) (prod lawC b2 r2)) (prod lawC b1 r3)) (prod lawC b0 r4))
set_option exponentiation.threshold 8192 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bez4 : check (poly cs) 7676 27 r_bez4 (castP [0])=true:=by decide
def s_bez4 (g z : K) : K:=(((((((((((val a4 g z)*(val l0 g z))+((val a3 g z)*(val l1 g z)))+((val a2 g z)*(val l2 g z)))+((val a1 g z)*(val l3 g z)))+((val a0 g z)*(val l4 g z)))+((val b4 g z)*(val r0 g z)))+((val b3 g z)*(val r1 g z)))+((val b2 g z)*(val r2 g z)))+((val b1 g z)*(val r3 g z)))+((val b0 g z)*(val r4 g z)))
theorem h_bez4 (g z : K) (p : Point cs g z) : val (castP [0]) g z=s_bez4 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bez4).symm
  simpa only [s_bez4,r_bez4,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero] using v

def r_bez5 : Form:=(together (together (together (together (together (together (together (together (together (together (together (prod lawC a5 l0) (prod lawC a4 l1)) (prod lawC a3 l2)) (prod lawC a2 l3)) (prod lawC a1 l4)) (prod lawC a0 l5)) (prod lawC b5 r0)) (prod lawC b4 r1)) (prod lawC b3 r2)) (prod lawC b2 r3)) (prod lawC b1 r4)) (prod lawC b0 r5))
set_option exponentiation.threshold 8192 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bez5 : check (poly cs) 7676 27 r_bez5 (castP [0])=true:=by decide
def s_bez5 (g z : K) : K:=(((((((((((((val a5 g z)*(val l0 g z))+((val a4 g z)*(val l1 g z)))+((val a3 g z)*(val l2 g z)))+((val a2 g z)*(val l3 g z)))+((val a1 g z)*(val l4 g z)))+((val a0 g z)*(val l5 g z)))+((val b5 g z)*(val r0 g z)))+((val b4 g z)*(val r1 g z)))+((val b3 g z)*(val r2 g z)))+((val b2 g z)*(val r3 g z)))+((val b1 g z)*(val r4 g z)))+((val b0 g z)*(val r5 g z)))
theorem h_bez5 (g z : K) (p : Point cs g z) : val (castP [0]) g z=s_bez5 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bez5).symm
  simpa only [s_bez5,r_bez5,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindBez28
