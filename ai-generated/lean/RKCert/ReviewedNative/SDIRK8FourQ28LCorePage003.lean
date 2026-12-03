module

public import RKCert.ReviewedNative.SDIRK8FourQ28LCorePage002

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LCore
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_minorA3 : Form:=(together (together (prod lawC v_cross20 n_201) (prod lawC v_cross21 n_211)) (prod lawC v_cross22 n_221))
set_option exponentiation.threshold 16384 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_minorA3 : check (poly cs) 10249 27 r_minorA3 a3=true:=by decide
def s_minorA3 (g z : K) : K:=((((s_cross20 g z)*(val n_201 g z))+((s_cross21 g z)*(val n_211 g z)))+((s_cross22 g z)*(val n_221 g z)))
theorem h_minorA3 (g z : K) (p : Point cs g z) : val a3 g z=s_minorA3 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_minorA3).symm
  simpa only [s_minorA3,r_minorA3,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_cross20 g z p,h_cross21 g z p,h_cross22 g z p] using v

def r_minorB0 : Form:=(together (together (prod lawC v_cross00 n_300) (prod lawC v_cross01 n_310)) (prod lawC v_cross02 n_320))
set_option exponentiation.threshold 16384 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_minorB0 : check (poly cs) 10255 27 r_minorB0 b0=true:=by decide
def s_minorB0 (g z : K) : K:=((((s_cross00 g z)*(val n_300 g z))+((s_cross01 g z)*(val n_310 g z)))+((s_cross02 g z)*(val n_320 g z)))
theorem h_minorB0 (g z : K) (p : Point cs g z) : val b0 g z=s_minorB0 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_minorB0).symm
  simpa only [s_minorB0,r_minorB0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_cross00 g z p,h_cross01 g z p,h_cross02 g z p] using v

def r_minorB1 : Form:=(together (together (together (prod lawC v_cross10 n_300) (prod lawC v_cross11 n_310)) (prod lawC v_cross12 n_320)) (together (together (prod lawC v_cross00 n_301) (prod lawC v_cross01 n_311)) (prod lawC v_cross02 n_321)))
set_option exponentiation.threshold 16384 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_minorB1 : check (poly cs) 11206 27 r_minorB1 b1=true:=by decide
def s_minorB1 (g z : K) : K:=(((((s_cross10 g z)*(val n_300 g z))+((s_cross11 g z)*(val n_310 g z)))+((s_cross12 g z)*(val n_320 g z)))+((((s_cross00 g z)*(val n_301 g z))+((s_cross01 g z)*(val n_311 g z)))+((s_cross02 g z)*(val n_321 g z))))
theorem h_minorB1 (g z : K) (p : Point cs g z) : val b1 g z=s_minorB1 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_minorB1).symm
  simpa only [s_minorB1,r_minorB1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_cross10 g z p,h_cross11 g z p,h_cross12 g z p,h_cross00 g z p,h_cross01 g z p,h_cross02 g z p] using v

def r_minorB2 : Form:=(together (together (together (prod lawC v_cross20 n_300) (prod lawC v_cross21 n_310)) (prod lawC v_cross22 n_320)) (together (together (prod lawC v_cross10 n_301) (prod lawC v_cross11 n_311)) (prod lawC v_cross12 n_321)))
set_option exponentiation.threshold 16384 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_minorB2 : check (poly cs) 11211 27 r_minorB2 b2=true:=by decide
def s_minorB2 (g z : K) : K:=(((((s_cross20 g z)*(val n_300 g z))+((s_cross21 g z)*(val n_310 g z)))+((s_cross22 g z)*(val n_320 g z)))+((((s_cross10 g z)*(val n_301 g z))+((s_cross11 g z)*(val n_311 g z)))+((s_cross12 g z)*(val n_321 g z))))
theorem h_minorB2 (g z : K) (p : Point cs g z) : val b2 g z=s_minorB2 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_minorB2).symm
  simpa only [s_minorB2,r_minorB2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_cross20 g z p,h_cross21 g z p,h_cross22 g z p,h_cross10 g z p,h_cross11 g z p,h_cross12 g z p] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LCore
