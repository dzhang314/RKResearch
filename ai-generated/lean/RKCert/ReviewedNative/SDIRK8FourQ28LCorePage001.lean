module

public import RKCert.ReviewedNative.SDIRK8FourQ28LCorePage000

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LCore
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_cross11 : Form:=(together (prod lawC (castP [1]) (minus (prod lawC n_020 n_101) (prod lawC n_000 n_121))) (minus (prod lawC n_021 n_100) (prod lawC n_001 n_120)))
set_option exponentiation.threshold 16384 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_cross11 : check (poly cs) 14041 27 r_cross11 v_cross11=true:=by decide
def s_cross11 (g z : K) : K:=((1*(((val n_020 g z)*(val n_101 g z))-((val n_000 g z)*(val n_121 g z))))+(((val n_021 g z)*(val n_100 g z))-((val n_001 g z)*(val n_120 g z))))
theorem h_cross11 (g z : K) (p : Point cs g z) : val v_cross11 g z=s_cross11 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_cross11).symm
  simpa only [s_cross11,r_cross11,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val] using v

def r_cross12 : Form:=(together (prod lawC (castP [1]) (minus (prod lawC n_000 n_111) (prod lawC n_010 n_101))) (minus (prod lawC n_001 n_110) (prod lawC n_011 n_100)))
set_option exponentiation.threshold 16384 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_cross12 : check (poly cs) 14026 27 r_cross12 v_cross12=true:=by decide
def s_cross12 (g z : K) : K:=((1*(((val n_000 g z)*(val n_111 g z))-((val n_010 g z)*(val n_101 g z))))+(((val n_001 g z)*(val n_110 g z))-((val n_011 g z)*(val n_100 g z))))
theorem h_cross12 (g z : K) (p : Point cs g z) : val v_cross12 g z=s_cross12 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_cross12).symm
  simpa only [s_cross12,r_cross12,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val] using v

def r_cross20 : Form:=(minus (prod lawC n_011 n_121) (prod lawC n_021 n_111))
set_option exponentiation.threshold 16384 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_cross20 : check (poly cs) 13571 27 r_cross20 v_cross20=true:=by decide
def s_cross20 (g z : K) : K:=(((val n_011 g z)*(val n_121 g z))-((val n_021 g z)*(val n_111 g z)))
theorem h_cross20 (g z : K) (p : Point cs g z) : val v_cross20 g z=s_cross20 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_cross20).symm
  simpa only [s_cross20,r_cross20,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero] using v

def r_cross21 : Form:=(minus (prod lawC n_021 n_101) (prod lawC n_001 n_121))
set_option exponentiation.threshold 16384 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_cross21 : check (poly cs) 13563 27 r_cross21 v_cross21=true:=by decide
def s_cross21 (g z : K) : K:=(((val n_021 g z)*(val n_101 g z))-((val n_001 g z)*(val n_121 g z)))
theorem h_cross21 (g z : K) (p : Point cs g z) : val v_cross21 g z=s_cross21 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_cross21).symm
  simpa only [s_cross21,r_cross21,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LCore
