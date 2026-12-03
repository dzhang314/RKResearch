module

public import RKCert.ReviewedNative.SDIRK8FourQ28LCoreData

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LCore
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_cross00 : Form:=(minus (prod lawC n_010 n_120) (prod lawC n_020 n_110))
set_option exponentiation.threshold 16384 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_cross00 : check (poly cs) 13563 27 r_cross00 v_cross00=true:=by decide
def s_cross00 (g z : K) : K:=(((val n_010 g z)*(val n_120 g z))-((val n_020 g z)*(val n_110 g z)))
theorem h_cross00 (g z : K) (p : Point cs g z) : val v_cross00 g z=s_cross00 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_cross00).symm
  simpa only [s_cross00,r_cross00,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero] using v

def r_cross01 : Form:=(minus (prod lawC n_020 n_100) (prod lawC n_000 n_120))
set_option exponentiation.threshold 16384 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_cross01 : check (poly cs) 13559 27 r_cross01 v_cross01=true:=by decide
def s_cross01 (g z : K) : K:=(((val n_020 g z)*(val n_100 g z))-((val n_000 g z)*(val n_120 g z)))
theorem h_cross01 (g z : K) (p : Point cs g z) : val v_cross01 g z=s_cross01 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_cross01).symm
  simpa only [s_cross01,r_cross01,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero] using v

def r_cross02 : Form:=(minus (prod lawC n_000 n_110) (prod lawC n_010 n_100))
set_option exponentiation.threshold 16384 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_cross02 : check (poly cs) 13539 27 r_cross02 v_cross02=true:=by decide
def s_cross02 (g z : K) : K:=(((val n_000 g z)*(val n_110 g z))-((val n_010 g z)*(val n_100 g z)))
theorem h_cross02 (g z : K) (p : Point cs g z) : val v_cross02 g z=s_cross02 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_cross02).symm
  simpa only [s_cross02,r_cross02,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero] using v

def r_cross10 : Form:=(together (prod lawC (castP [1]) (minus (prod lawC n_010 n_121) (prod lawC n_020 n_111))) (minus (prod lawC n_011 n_120) (prod lawC n_021 n_110)))
set_option exponentiation.threshold 16384 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_cross10 : check (poly cs) 14050 27 r_cross10 v_cross10=true:=by decide
def s_cross10 (g z : K) : K:=((1*(((val n_010 g z)*(val n_121 g z))-((val n_020 g z)*(val n_111 g z))))+(((val n_011 g z)*(val n_120 g z))-((val n_021 g z)*(val n_110 g z))))
theorem h_cross10 (g z : K) (p : Point cs g z) : val v_cross10 g z=s_cross10 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_cross10).symm
  simpa only [s_cross10,r_cross10,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LCore
