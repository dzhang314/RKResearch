module

public import RKCert.ReviewedNative.SDIRK8BlindBez28Page003

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindBez28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_bez8 : Form:=(together (together (together (together (together (together (together (prod lawC a6 l2) (prod lawC a5 l3)) (prod lawC a4 l4)) (prod lawC a3 l5)) (prod lawC b6 r2)) (prod lawC b5 r3)) (prod lawC b4 r4)) (prod lawC b3 r5))
set_option exponentiation.threshold 8192 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bez8 : check (poly cs) 7670 27 r_bez8 (castP [0])=true:=by decide
def s_bez8 (g z : K) : K:=(((((((((val a6 g z)*(val l2 g z))+((val a5 g z)*(val l3 g z)))+((val a4 g z)*(val l4 g z)))+((val a3 g z)*(val l5 g z)))+((val b6 g z)*(val r2 g z)))+((val b5 g z)*(val r3 g z)))+((val b4 g z)*(val r4 g z)))+((val b3 g z)*(val r5 g z)))
theorem h_bez8 (g z : K) (p : Point cs g z) : val (castP [0]) g z=s_bez8 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bez8).symm
  simpa only [s_bez8,r_bez8,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero] using v

def r_bez9 : Form:=(together (together (together (together (together (prod lawC a6 l3) (prod lawC a5 l4)) (prod lawC a4 l5)) (prod lawC b6 r3)) (prod lawC b5 r4)) (prod lawC b4 r5))
set_option exponentiation.threshold 8192 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bez9 : check (poly cs) 7667 27 r_bez9 (castP [0])=true:=by decide
def s_bez9 (g z : K) : K:=(((((((val a6 g z)*(val l3 g z))+((val a5 g z)*(val l4 g z)))+((val a4 g z)*(val l5 g z)))+((val b6 g z)*(val r3 g z)))+((val b5 g z)*(val r4 g z)))+((val b4 g z)*(val r5 g z)))
theorem h_bez9 (g z : K) (p : Point cs g z) : val (castP [0]) g z=s_bez9 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bez9).symm
  simpa only [s_bez9,r_bez9,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindBez28
