module

public import RKCert.ReviewedNative.SDIRK8FourQ28ZPayPage008

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28ZPay
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_mix211 : Form:=(together (prod lawC r0 (castP [0])) (together (prod lawC r1 (castP [0])) (together (prod lawC r2 (castP [0])) (together (prod lawC r3 (castP [0])) (together (prod lawC r4 (castP [0])) (together (prod lawC r5 (castP [0])) (together (prod lawC r6 (castP [0])) (together (prod lawC r7 (castP [1])) (together (prod lawC r8 w101) (together (prod lawC r9 w111) (castP [0])))))))))))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_mix211 : check (poly cs) 1666 27 r_mix211 FourQ28ZCore.n_211=true:=by decide
def s_mix211 (g z : K) : K:=(((val r0 g z)*0)+(((val r1 g z)*0)+(((val r2 g z)*0)+(((val r3 g z)*0)+(((val r4 g z)*0)+(((val r5 g z)*0)+(((val r6 g z)*0)+(((val r7 g z)*1)+(((val r8 g z)*(val w101 g z))+(((val r9 g z)*(val w111 g z))+0))))))))))
theorem h_mix211 (g z : K) (p : Point cs g z) : val FourQ28ZCore.n_211 g z=s_mix211 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_mix211).symm
  simpa only [s_mix211,r_mix211,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val] using v

def r_mix220 : Form:=(together (prod lawC e0 (atom 2 [1] [])) (together (prod lawC e1 (atom 3 [1] [])) (together (prod lawC e2 (atom 4 [1] [])) (together (prod lawC e3 (atom 5 [1] [])) (together (prod lawC e4 (atom 6 [1] [])) (together (prod lawC e5 (atom 7 [1] [])) (together (prod lawC e6 (castP [0])) (together (prod lawC e7 (castP [0])) (together (prod lawC e8 w102) (together (prod lawC e9 w112) (castP [0])))))))))))
set_option exponentiation.threshold 8192 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_mix220 : check (poly cs) 6775 27 r_mix220 FourQ28ZCore.n_220=true:=by decide
def s_mix220 (g z : K) : K:=(((val e0 g z)*(1/((2+1:ℕ):K)))+(((val e1 g z)*(1/((3+1:ℕ):K)))+(((val e2 g z)*(1/((4+1:ℕ):K)))+(((val e3 g z)*(1/((5+1:ℕ):K)))+(((val e4 g z)*(1/((6+1:ℕ):K)))+(((val e5 g z)*(1/((7+1:ℕ):K)))+(((val e6 g z)*0)+(((val e7 g z)*0)+(((val e8 g z)*(val w102 g z))+(((val e9 g z)*(val w112 g z))+0))))))))))
theorem h_mix220 (g z : K) (p : Point cs g z) : val FourQ28ZCore.n_220 g z=s_mix220 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_mix220).symm
  simpa only [s_mix220,r_mix220,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,exact_frac 2 g z,exact_frac 3 g z,exact_frac 4 g z,exact_frac 5 g z,exact_frac 6 g z,exact_frac 7 g z,int_val] using v

def r_mix221 : Form:=(together (prod lawC r0 (atom 2 [1] [])) (together (prod lawC r1 (atom 3 [1] [])) (together (prod lawC r2 (atom 4 [1] [])) (together (prod lawC r3 (atom 5 [1] [])) (together (prod lawC r4 (atom 6 [1] [])) (together (prod lawC r5 (atom 7 [1] [])) (together (prod lawC r6 (castP [0])) (together (prod lawC r7 (castP [0])) (together (prod lawC r8 w102) (together (prod lawC r9 w112) (castP [0])))))))))))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_mix221 : check (poly cs) 1703 27 r_mix221 FourQ28ZCore.n_221=true:=by decide
def s_mix221 (g z : K) : K:=(((val r0 g z)*(1/((2+1:ℕ):K)))+(((val r1 g z)*(1/((3+1:ℕ):K)))+(((val r2 g z)*(1/((4+1:ℕ):K)))+(((val r3 g z)*(1/((5+1:ℕ):K)))+(((val r4 g z)*(1/((6+1:ℕ):K)))+(((val r5 g z)*(1/((7+1:ℕ):K)))+(((val r6 g z)*0)+(((val r7 g z)*0)+(((val r8 g z)*(val w102 g z))+(((val r9 g z)*(val w112 g z))+0))))))))))
theorem h_mix221 (g z : K) (p : Point cs g z) : val FourQ28ZCore.n_221 g z=s_mix221 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_mix221).symm
  simpa only [s_mix221,r_mix221,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,exact_frac 2 g z,exact_frac 3 g z,exact_frac 4 g z,exact_frac 5 g z,exact_frac 6 g z,exact_frac 7 g z,int_val] using v

def r_mix300 : Form:=(together (prod lawC e0 (castP [0])) (together (prod lawC e1 (castP [0])) (together (prod lawC e2 (castP [0])) (together (prod lawC e3 (castP [0])) (together (prod lawC e4 (castP [0])) (together (prod lawC e5 (castP [1])) (together (prod lawC e6 (castP [0])) (together (prod lawC e7 w100) (together (prod lawC e8 w110) (together (prod lawC e9 w120) (castP [0])))))))))))
set_option exponentiation.threshold 8192 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_mix300 : check (poly cs) 7009 27 r_mix300 FourQ28ZCore.n_300=true:=by decide
def s_mix300 (g z : K) : K:=(((val e0 g z)*0)+(((val e1 g z)*0)+(((val e2 g z)*0)+(((val e3 g z)*0)+(((val e4 g z)*0)+(((val e5 g z)*1)+(((val e6 g z)*0)+(((val e7 g z)*(val w100 g z))+(((val e8 g z)*(val w110 g z))+(((val e9 g z)*(val w120 g z))+0))))))))))
theorem h_mix300 (g z : K) (p : Point cs g z) : val FourQ28ZCore.n_300 g z=s_mix300 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_mix300).symm
  simpa only [s_mix300,r_mix300,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28ZPay
