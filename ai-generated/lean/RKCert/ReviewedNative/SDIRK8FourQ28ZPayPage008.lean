module

public import RKCert.ReviewedNative.SDIRK8FourQ28ZPayPage007

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28ZPay
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_mix121 : Form:=(together (prod lawC r0 (atom 1 [1] [])) (together (prod lawC r1 (atom 2 [1] [])) (together (prod lawC r2 (atom 3 [1] [])) (together (prod lawC r3 (atom 4 [1] [])) (together (prod lawC r4 (atom 5 [1] [])) (together (prod lawC r5 (atom 6 [1] [])) (together (prod lawC r6 (atom 7 [1] [])) (together (prod lawC r7 (castP [0])) (together (prod lawC r8 (castP [0])) (together (prod lawC r9 w102) (castP [0])))))))))))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_mix121 : check (poly cs) 1696 27 r_mix121 FourQ28ZCore.n_121=true:=by decide
def s_mix121 (g z : K) : K:=(((val r0 g z)*(1/((1+1:ℕ):K)))+(((val r1 g z)*(1/((2+1:ℕ):K)))+(((val r2 g z)*(1/((3+1:ℕ):K)))+(((val r3 g z)*(1/((4+1:ℕ):K)))+(((val r4 g z)*(1/((5+1:ℕ):K)))+(((val r5 g z)*(1/((6+1:ℕ):K)))+(((val r6 g z)*(1/((7+1:ℕ):K)))+(((val r7 g z)*0)+(((val r8 g z)*0)+(((val r9 g z)*(val w102 g z))+0))))))))))
theorem h_mix121 (g z : K) (p : Point cs g z) : val FourQ28ZCore.n_121 g z=s_mix121 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_mix121).symm
  simpa only [s_mix121,r_mix121,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,exact_frac 1 g z,exact_frac 2 g z,exact_frac 3 g z,exact_frac 4 g z,exact_frac 5 g z,exact_frac 6 g z,exact_frac 7 g z,int_val] using v

def r_mix200 : Form:=(together (prod lawC e0 (castP [0])) (together (prod lawC e1 (castP [0])) (together (prod lawC e2 (castP [0])) (together (prod lawC e3 (castP [0])) (together (prod lawC e4 (castP [0])) (together (prod lawC e5 (castP [0])) (together (prod lawC e6 (castP [1])) (together (prod lawC e7 (castP [0])) (together (prod lawC e8 w100) (together (prod lawC e9 w110) (castP [0])))))))))))
set_option exponentiation.threshold 8192 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_mix200 : check (poly cs) 6750 27 r_mix200 FourQ28ZCore.n_200=true:=by decide
def s_mix200 (g z : K) : K:=(((val e0 g z)*0)+(((val e1 g z)*0)+(((val e2 g z)*0)+(((val e3 g z)*0)+(((val e4 g z)*0)+(((val e5 g z)*0)+(((val e6 g z)*1)+(((val e7 g z)*0)+(((val e8 g z)*(val w100 g z))+(((val e9 g z)*(val w110 g z))+0))))))))))
theorem h_mix200 (g z : K) (p : Point cs g z) : val FourQ28ZCore.n_200 g z=s_mix200 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_mix200).symm
  simpa only [s_mix200,r_mix200,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val] using v

def r_mix201 : Form:=(together (prod lawC r0 (castP [0])) (together (prod lawC r1 (castP [0])) (together (prod lawC r2 (castP [0])) (together (prod lawC r3 (castP [0])) (together (prod lawC r4 (castP [0])) (together (prod lawC r5 (castP [0])) (together (prod lawC r6 (castP [1])) (together (prod lawC r7 (castP [0])) (together (prod lawC r8 w100) (together (prod lawC r9 w110) (castP [0])))))))))))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_mix201 : check (poly cs) 1668 27 r_mix201 FourQ28ZCore.n_201=true:=by decide
def s_mix201 (g z : K) : K:=(((val r0 g z)*0)+(((val r1 g z)*0)+(((val r2 g z)*0)+(((val r3 g z)*0)+(((val r4 g z)*0)+(((val r5 g z)*0)+(((val r6 g z)*1)+(((val r7 g z)*0)+(((val r8 g z)*(val w100 g z))+(((val r9 g z)*(val w110 g z))+0))))))))))
theorem h_mix201 (g z : K) (p : Point cs g z) : val FourQ28ZCore.n_201 g z=s_mix201 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_mix201).symm
  simpa only [s_mix201,r_mix201,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val] using v

def r_mix210 : Form:=(together (prod lawC e0 (castP [0])) (together (prod lawC e1 (castP [0])) (together (prod lawC e2 (castP [0])) (together (prod lawC e3 (castP [0])) (together (prod lawC e4 (castP [0])) (together (prod lawC e5 (castP [0])) (together (prod lawC e6 (castP [0])) (together (prod lawC e7 (castP [1])) (together (prod lawC e8 w101) (together (prod lawC e9 w111) (castP [0])))))))))))
set_option exponentiation.threshold 8192 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_mix210 : check (poly cs) 6748 27 r_mix210 FourQ28ZCore.n_210=true:=by decide
def s_mix210 (g z : K) : K:=(((val e0 g z)*0)+(((val e1 g z)*0)+(((val e2 g z)*0)+(((val e3 g z)*0)+(((val e4 g z)*0)+(((val e5 g z)*0)+(((val e6 g z)*0)+(((val e7 g z)*1)+(((val e8 g z)*(val w101 g z))+(((val e9 g z)*(val w111 g z))+0))))))))))
theorem h_mix210 (g z : K) (p : Point cs g z) : val FourQ28ZCore.n_210 g z=s_mix210 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_mix210).symm
  simpa only [s_mix210,r_mix210,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28ZPay
