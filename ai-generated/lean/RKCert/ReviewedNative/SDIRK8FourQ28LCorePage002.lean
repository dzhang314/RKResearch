module

public import RKCert.ReviewedNative.SDIRK8FourQ28LCorePage001

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LCore
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_cross22 : Form:=(minus (prod lawC n_001 n_111) (prod lawC n_011 n_101))
set_option exponentiation.threshold 16384 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_cross22 : check (poly cs) 13547 27 r_cross22 v_cross22=true:=by decide
def s_cross22 (g z : K) : K:=(((val n_001 g z)*(val n_111 g z))-((val n_011 g z)*(val n_101 g z)))
theorem h_cross22 (g z : K) (p : Point cs g z) : val v_cross22 g z=s_cross22 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_cross22).symm
  simpa only [s_cross22,r_cross22,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero] using v

def r_minorA0 : Form:=(together (together (prod lawC v_cross00 n_200) (prod lawC v_cross01 n_210)) (prod lawC v_cross02 n_220))
set_option exponentiation.threshold 16384 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_minorA0 : check (poly cs) 10242 27 r_minorA0 a0=true:=by decide
def s_minorA0 (g z : K) : K:=((((s_cross00 g z)*(val n_200 g z))+((s_cross01 g z)*(val n_210 g z)))+((s_cross02 g z)*(val n_220 g z)))
theorem h_minorA0 (g z : K) (p : Point cs g z) : val a0 g z=s_minorA0 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_minorA0).symm
  simpa only [s_minorA0,r_minorA0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_cross00 g z p,h_cross01 g z p,h_cross02 g z p] using v

def r_minorA1 : Form:=(together (together (together (prod lawC v_cross10 n_200) (prod lawC v_cross11 n_210)) (prod lawC v_cross12 n_220)) (together (together (prod lawC v_cross00 n_201) (prod lawC v_cross01 n_211)) (prod lawC v_cross02 n_221)))
set_option exponentiation.threshold 16384 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_minorA1 : check (poly cs) 11193 27 r_minorA1 a1=true:=by decide
def s_minorA1 (g z : K) : K:=(((((s_cross10 g z)*(val n_200 g z))+((s_cross11 g z)*(val n_210 g z)))+((s_cross12 g z)*(val n_220 g z)))+((((s_cross00 g z)*(val n_201 g z))+((s_cross01 g z)*(val n_211 g z)))+((s_cross02 g z)*(val n_221 g z))))
theorem h_minorA1 (g z : K) (p : Point cs g z) : val a1 g z=s_minorA1 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_minorA1).symm
  simpa only [s_minorA1,r_minorA1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_cross10 g z p,h_cross11 g z p,h_cross12 g z p,h_cross00 g z p,h_cross01 g z p,h_cross02 g z p] using v

def r_minorA2 : Form:=(together (together (together (prod lawC v_cross20 n_200) (prod lawC v_cross21 n_210)) (prod lawC v_cross22 n_220)) (together (together (prod lawC v_cross10 n_201) (prod lawC v_cross11 n_211)) (prod lawC v_cross12 n_221)))
set_option exponentiation.threshold 16384 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_minorA2 : check (poly cs) 11201 27 r_minorA2 a2=true:=by decide
def s_minorA2 (g z : K) : K:=(((((s_cross20 g z)*(val n_200 g z))+((s_cross21 g z)*(val n_210 g z)))+((s_cross22 g z)*(val n_220 g z)))+((((s_cross10 g z)*(val n_201 g z))+((s_cross11 g z)*(val n_211 g z)))+((s_cross12 g z)*(val n_221 g z))))
theorem h_minorA2 (g z : K) (p : Point cs g z) : val a2 g z=s_minorA2 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_minorA2).symm
  simpa only [s_minorA2,r_minorA2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_cross20 g z p,h_cross21 g z p,h_cross22 g z p,h_cross10 g z p,h_cross11 g z p,h_cross12 g z p] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LCore
