module

public import RKCert.ReviewedNative.SDIRK8BlindBez28Page002

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindBez28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_bez6 : Form:=(together (together (together (together (together (together (together (together (together (together (together (prod lawC a6 l0) (prod lawC a5 l1)) (prod lawC a4 l2)) (prod lawC a3 l3)) (prod lawC a2 l4)) (prod lawC a1 l5)) (prod lawC b6 r0)) (prod lawC b5 r1)) (prod lawC b4 r2)) (prod lawC b3 r3)) (prod lawC b2 r4)) (prod lawC b1 r5))
set_option exponentiation.threshold 8192 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bez6 : check (poly cs) 7676 27 r_bez6 (castP [0])=true:=by decide
def s_bez6 (g z : K) : K:=(((((((((((((val a6 g z)*(val l0 g z))+((val a5 g z)*(val l1 g z)))+((val a4 g z)*(val l2 g z)))+((val a3 g z)*(val l3 g z)))+((val a2 g z)*(val l4 g z)))+((val a1 g z)*(val l5 g z)))+((val b6 g z)*(val r0 g z)))+((val b5 g z)*(val r1 g z)))+((val b4 g z)*(val r2 g z)))+((val b3 g z)*(val r3 g z)))+((val b2 g z)*(val r4 g z)))+((val b1 g z)*(val r5 g z)))
theorem h_bez6 (g z : K) (p : Point cs g z) : val (castP [0]) g z=s_bez6 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bez6).symm
  simpa only [s_bez6,r_bez6,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero] using v

def r_bez7 : Form:=(together (together (together (together (together (together (together (together (together (prod lawC a6 l1) (prod lawC a5 l2)) (prod lawC a4 l3)) (prod lawC a3 l4)) (prod lawC a2 l5)) (prod lawC b6 r1)) (prod lawC b5 r2)) (prod lawC b4 r3)) (prod lawC b3 r4)) (prod lawC b2 r5))
set_option exponentiation.threshold 8192 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bez7 : check (poly cs) 7675 27 r_bez7 (castP [0])=true:=by decide
def s_bez7 (g z : K) : K:=(((((((((((val a6 g z)*(val l1 g z))+((val a5 g z)*(val l2 g z)))+((val a4 g z)*(val l3 g z)))+((val a3 g z)*(val l4 g z)))+((val a2 g z)*(val l5 g z)))+((val b6 g z)*(val r1 g z)))+((val b5 g z)*(val r2 g z)))+((val b4 g z)*(val r3 g z)))+((val b3 g z)*(val r4 g z)))+((val b2 g z)*(val r5 g z)))
theorem h_bez7 (g z : K) (p : Point cs g z) : val (castP [0]) g z=s_bez7 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bez7).symm
  simpa only [s_bez7,r_bez7,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindBez28
