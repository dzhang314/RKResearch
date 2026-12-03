module

public import RKCert.ReviewedNative.SDIRK8FourQ28ZPayPage010

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28ZPay
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_mix321 : Form:=(together (prod lawC r0 (atom 3 [1] [])) (together (prod lawC r1 (atom 4 [1] [])) (together (prod lawC r2 (atom 5 [1] [])) (together (prod lawC r3 (atom 6 [1] [])) (together (prod lawC r4 (atom 7 [1] [])) (together (prod lawC r5 (castP [0])) (together (prod lawC r6 (castP [0])) (together (prod lawC r7 w102) (together (prod lawC r8 w112) (together (prod lawC r9 w122) (castP [0])))))))))))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_mix321 : check (poly cs) 1963 27 r_mix321 FourQ28ZCore.n_321=true:=by decide
def s_mix321 (g z : K) : K:=(((val r0 g z)*(1/((3+1:ℕ):K)))+(((val r1 g z)*(1/((4+1:ℕ):K)))+(((val r2 g z)*(1/((5+1:ℕ):K)))+(((val r3 g z)*(1/((6+1:ℕ):K)))+(((val r4 g z)*(1/((7+1:ℕ):K)))+(((val r5 g z)*0)+(((val r6 g z)*0)+(((val r7 g z)*(val w102 g z))+(((val r8 g z)*(val w112 g z))+(((val r9 g z)*(val w122 g z))+0))))))))))
theorem h_mix321 (g z : K) (p : Point cs g z) : val FourQ28ZCore.n_321 g z=s_mix321 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_mix321).symm
  simpa only [s_mix321,r_mix321,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,exact_frac 3 g z,exact_frac 4 g z,exact_frac 5 g z,exact_frac 6 g z,exact_frac 7 g z,int_val] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28ZPay
