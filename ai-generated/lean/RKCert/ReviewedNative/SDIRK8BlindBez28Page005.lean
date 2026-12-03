module

public import RKCert.ReviewedNative.SDIRK8BlindBez28Page004

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindBez28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_bez10 : Form:=(together (together (together (prod lawC a6 l4) (prod lawC a5 l5)) (prod lawC b6 r4)) (prod lawC b5 r5))
set_option exponentiation.threshold 8192 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bez10 : check (poly cs) 7657 27 r_bez10 (castP [0])=true:=by decide
def s_bez10 (g z : K) : K:=(((((val a6 g z)*(val l4 g z))+((val a5 g z)*(val l5 g z)))+((val b6 g z)*(val r4 g z)))+((val b5 g z)*(val r5 g z)))
theorem h_bez10 (g z : K) (p : Point cs g z) : val (castP [0]) g z=s_bez10 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bez10).symm
  simpa only [s_bez10,r_bez10,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero] using v

def r_bez11 : Form:=(together (prod lawC a6 l5) (prod lawC b6 r5))
set_option exponentiation.threshold 8192 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bez11 : check (poly cs) 7643 1 r_bez11 (castP [0])=true:=by decide
def s_bez11 (g z : K) : K:=(((val a6 g z)*(val l5 g z))+((val b6 g z)*(val r5 g z)))
theorem h_bez11 (g z : K) (p : Point cs g z) : val (castP [0]) g z=s_bez11 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bez11).symm
  simpa only [s_bez11,r_bez11,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindBez28
