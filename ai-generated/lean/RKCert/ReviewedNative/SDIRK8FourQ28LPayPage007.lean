module

public import RKCert.ReviewedNative.SDIRK8FourQ28LPayPage006

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LPay
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_mix101 : Form:=(together (prod lawC r0 (castP [0])) (together (prod lawC r1 (castP [0])) (together (prod lawC r2 (castP [0])) (together (prod lawC r3 (castP [0])) (together (prod lawC r4 (castP [0])) (together (prod lawC r5 (castP [0])) (together (prod lawC r6 (castP [0])) (together (prod lawC r7 (castP [1])) (together (prod lawC r8 (castP [0])) (together (prod lawC r9 w100) (castP [0])))))))))))
set_option exponentiation.threshold 8192 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_mix101 : check (poly cs) 5283 27 r_mix101 FourQ28LCore.n_101=true:=by decide
def s_mix101 (g z : K) : K:=(((val r0 g z)*0)+(((val r1 g z)*0)+(((val r2 g z)*0)+(((val r3 g z)*0)+(((val r4 g z)*0)+(((val r5 g z)*0)+(((val r6 g z)*0)+(((val r7 g z)*1)+(((val r8 g z)*0)+(((val r9 g z)*(val w100 g z))+0))))))))))
theorem h_mix101 (g z : K) (p : Point cs g z) : val FourQ28LCore.n_101 g z=s_mix101 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_mix101).symm
  simpa only [s_mix101,r_mix101,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val] using v

def r_mix110 : Form:=(together (prod lawC e0 (castP [0])) (together (prod lawC e1 (castP [0])) (together (prod lawC e2 (castP [0])) (together (prod lawC e3 (castP [0])) (together (prod lawC e4 (castP [0])) (together (prod lawC e5 (castP [0])) (together (prod lawC e6 (castP [0])) (together (prod lawC e7 (castP [0])) (together (prod lawC e8 (castP [1])) (together (prod lawC e9 w101) (castP [0])))))))))))
set_option exponentiation.threshold 8192 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_mix110 : check (poly cs) 4882 1 r_mix110 FourQ28LCore.n_110=true:=by decide
def s_mix110 (g z : K) : K:=(((val e0 g z)*0)+(((val e1 g z)*0)+(((val e2 g z)*0)+(((val e3 g z)*0)+(((val e4 g z)*0)+(((val e5 g z)*0)+(((val e6 g z)*0)+(((val e7 g z)*0)+(((val e8 g z)*1)+(((val e9 g z)*(val w101 g z))+0))))))))))
theorem h_mix110 (g z : K) (p : Point cs g z) : val FourQ28LCore.n_110 g z=s_mix110 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_mix110).symm
  simpa only [s_mix110,r_mix110,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val] using v

def r_mix111 : Form:=(together (prod lawC r0 (castP [0])) (together (prod lawC r1 (castP [0])) (together (prod lawC r2 (castP [0])) (together (prod lawC r3 (castP [0])) (together (prod lawC r4 (castP [0])) (together (prod lawC r5 (castP [0])) (together (prod lawC r6 (castP [0])) (together (prod lawC r7 (castP [0])) (together (prod lawC r8 (castP [1])) (together (prod lawC r9 w101) (castP [0])))))))))))
set_option exponentiation.threshold 8192 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_mix111 : check (poly cs) 4885 1 r_mix111 FourQ28LCore.n_111=true:=by decide
def s_mix111 (g z : K) : K:=(((val r0 g z)*0)+(((val r1 g z)*0)+(((val r2 g z)*0)+(((val r3 g z)*0)+(((val r4 g z)*0)+(((val r5 g z)*0)+(((val r6 g z)*0)+(((val r7 g z)*0)+(((val r8 g z)*1)+(((val r9 g z)*(val w101 g z))+0))))))))))
theorem h_mix111 (g z : K) (p : Point cs g z) : val FourQ28LCore.n_111 g z=s_mix111 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_mix111).symm
  simpa only [s_mix111,r_mix111,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val] using v

def r_mix120 : Form:=(together (prod lawC e0 (atom 1 [1] [])) (together (prod lawC e1 (atom 2 [1] [])) (together (prod lawC e2 (atom 3 [1] [])) (together (prod lawC e3 (atom 4 [1] [])) (together (prod lawC e4 (atom 5 [1] [])) (together (prod lawC e5 (atom 6 [1] [])) (together (prod lawC e6 (atom 7 [1] [])) (together (prod lawC e7 (castP [0])) (together (prod lawC e8 (castP [0])) (together (prod lawC e9 w102) (castP [0])))))))))))
set_option exponentiation.threshold 8192 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_mix120 : check (poly cs) 5557 27 r_mix120 FourQ28LCore.n_120=true:=by decide
def s_mix120 (g z : K) : K:=(((val e0 g z)*(1/((1+1:ℕ):K)))+(((val e1 g z)*(1/((2+1:ℕ):K)))+(((val e2 g z)*(1/((3+1:ℕ):K)))+(((val e3 g z)*(1/((4+1:ℕ):K)))+(((val e4 g z)*(1/((5+1:ℕ):K)))+(((val e5 g z)*(1/((6+1:ℕ):K)))+(((val e6 g z)*(1/((7+1:ℕ):K)))+(((val e7 g z)*0)+(((val e8 g z)*0)+(((val e9 g z)*(val w102 g z))+0))))))))))
theorem h_mix120 (g z : K) (p : Point cs g z) : val FourQ28LCore.n_120 g z=s_mix120 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_mix120).symm
  simpa only [s_mix120,r_mix120,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,exact_frac 1 g z,exact_frac 2 g z,exact_frac 3 g z,exact_frac 4 g z,exact_frac 5 g z,exact_frac 6 g z,exact_frac 7 g z,int_val] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LPay
