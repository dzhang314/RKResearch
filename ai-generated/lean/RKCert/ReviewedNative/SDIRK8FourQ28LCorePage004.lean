module

public import RKCert.ReviewedNative.SDIRK8FourQ28LCorePage003

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LCore
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_minorB3 : Form:=(together (together (prod lawC v_cross20 n_301) (prod lawC v_cross21 n_311)) (prod lawC v_cross22 n_321))
set_option exponentiation.threshold 16384 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_minorB3 : check (poly cs) 10263 27 r_minorB3 b3=true:=by decide
def s_minorB3 (g z : K) : K:=((((s_cross20 g z)*(val n_301 g z))+((s_cross21 g z)*(val n_311 g z)))+((s_cross22 g z)*(val n_321 g z)))
theorem h_minorB3 (g z : K) (p : Point cs g z) : val b3 g z=s_minorB3 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_minorB3).symm
  simpa only [s_minorB3,r_minorB3,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_cross20 g z p,h_cross21 g z p,h_cross22 g z p] using v

def r_bez0 : Form:=(together (prod lawC a0 u0) (prod lawC b0 v0))
set_option exponentiation.threshold 16384 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bez0 : check (poly cs) 13717 27 r_bez0 (castP [1])=true:=by decide
def s_bez0 (g z : K) : K:=(((s_minorA0 g z)*(val u0 g z))+((s_minorB0 g z)*(val v0 g z)))
theorem h_bez0 (g z : K) (p : Point cs g z) : val (castP [1]) g z=s_bez0 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bez0).symm
  simpa only [s_bez0,r_bez0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_minorA0 g z p,h_minorB0 g z p] using v

def r_bez1 : Form:=(together (together (together (prod lawC a1 u0) (prod lawC a0 u1)) (prod lawC b1 v0)) (prod lawC b0 v1))
set_option exponentiation.threshold 16384 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bez1 : check (poly cs) 14189 27 r_bez1 (castP [0])=true:=by decide
def s_bez1 (g z : K) : K:=(((((s_minorA1 g z)*(val u0 g z))+((s_minorA0 g z)*(val u1 g z)))+((s_minorB1 g z)*(val v0 g z)))+((s_minorB0 g z)*(val v1 g z)))
theorem h_bez1 (g z : K) (p : Point cs g z) : val (castP [0]) g z=s_bez1 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bez1).symm
  simpa only [s_bez1,r_bez1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_minorA1 g z p,h_minorA0 g z p,h_minorB1 g z p,h_minorB0 g z p] using v

def r_bez2 : Form:=(together (together (together (together (together (prod lawC a2 u0) (prod lawC a1 u1)) (prod lawC a0 u2)) (prod lawC b2 v0)) (prod lawC b1 v1)) (prod lawC b0 v2))
set_option exponentiation.threshold 16384 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bez2 : check (poly cs) 14189 27 r_bez2 (castP [0])=true:=by decide
def s_bez2 (g z : K) : K:=(((((((s_minorA2 g z)*(val u0 g z))+((s_minorA1 g z)*(val u1 g z)))+((s_minorA0 g z)*(val u2 g z)))+((s_minorB2 g z)*(val v0 g z)))+((s_minorB1 g z)*(val v1 g z)))+((s_minorB0 g z)*(val v2 g z)))
theorem h_bez2 (g z : K) (p : Point cs g z) : val (castP [0]) g z=s_bez2 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bez2).symm
  simpa only [s_bez2,r_bez2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_minorA2 g z p,h_minorA1 g z p,h_minorA0 g z p,h_minorB2 g z p,h_minorB1 g z p,h_minorB0 g z p] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LCore
