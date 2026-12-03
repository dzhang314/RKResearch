module

public import RKCert.ReviewedNative.SDIRK8FourQ28LCorePage004

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LCore
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_bez3 : Form:=(together (together (together (together (together (prod lawC a3 u0) (prod lawC a2 u1)) (prod lawC a1 u2)) (prod lawC b3 v0)) (prod lawC b2 v1)) (prod lawC b1 v2))
set_option exponentiation.threshold 16384 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bez3 : check (poly cs) 14190 27 r_bez3 (castP [0])=true:=by decide
def s_bez3 (g z : K) : K:=(((((((s_minorA3 g z)*(val u0 g z))+((s_minorA2 g z)*(val u1 g z)))+((s_minorA1 g z)*(val u2 g z)))+((s_minorB3 g z)*(val v0 g z)))+((s_minorB2 g z)*(val v1 g z)))+((s_minorB1 g z)*(val v2 g z)))
theorem h_bez3 (g z : K) (p : Point cs g z) : val (castP [0]) g z=s_bez3 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bez3).symm
  simpa only [s_bez3,r_bez3,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_minorA3 g z p,h_minorA2 g z p,h_minorA1 g z p,h_minorB3 g z p,h_minorB2 g z p,h_minorB1 g z p] using v

def r_bez4 : Form:=(together (together (together (prod lawC a3 u1) (prod lawC a2 u2)) (prod lawC b3 v1)) (prod lawC b2 v2))
set_option exponentiation.threshold 16384 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bez4 : check (poly cs) 14185 27 r_bez4 (castP [0])=true:=by decide
def s_bez4 (g z : K) : K:=(((((s_minorA3 g z)*(val u1 g z))+((s_minorA2 g z)*(val u2 g z)))+((s_minorB3 g z)*(val v1 g z)))+((s_minorB2 g z)*(val v2 g z)))
theorem h_bez4 (g z : K) (p : Point cs g z) : val (castP [0]) g z=s_bez4 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bez4).symm
  simpa only [s_bez4,r_bez4,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_minorA3 g z p,h_minorA2 g z p,h_minorB3 g z p,h_minorB2 g z p] using v

def r_bez5 : Form:=(together (prod lawC a3 u2) (prod lawC b3 v2))
set_option exponentiation.threshold 16384 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bez5 : check (poly cs) 13534 27 r_bez5 (castP [0])=true:=by decide
def s_bez5 (g z : K) : K:=(((s_minorA3 g z)*(val u2 g z))+((s_minorB3 g z)*(val v2 g z)))
theorem h_bez5 (g z : K) (p : Point cs g z) : val (castP [0]) g z=s_bez5 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bez5).symm
  simpa only [s_bez5,r_bez5,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_minorA3 g z p,h_minorB3 g z p] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LCore
