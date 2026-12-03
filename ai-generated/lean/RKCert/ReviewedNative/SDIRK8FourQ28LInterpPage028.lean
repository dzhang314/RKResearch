module

public import RKCert.ReviewedNative.SDIRK8FourQ28LInterpPage027

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_bRear3 : Form:=(together (prod lawC FourQ28LPay.r0 (castP [1])) (together (prod lawC FourQ28LPay.r1 v_bu1) (together (prod lawC FourQ28LPay.r2 v_bu2) (together (prod lawC FourQ28LPay.r3 v_bu3) (together (prod lawC FourQ28LPay.r4 v_bu4) (together (prod lawC FourQ28LPay.r5 v_bu5) (together (prod lawC FourQ28LPay.r6 v_bu6) (together (prod lawC FourQ28LPay.r7 v_bu7) (together (prod lawC FourQ28LPay.r8 v_bu8) (together (prod lawC FourQ28LPay.r9 v_bu9) (castP [0])))))))))))
set_option exponentiation.threshold 4096 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bRear3 : check (poly cs) 3989 27 r_bRear3 D28R.v_root=true:=by decide
def s_bRear3 (g z : K) : K:=(((val FourQ28LPay.r0 g z)*1)+(((val FourQ28LPay.r1 g z)*(s_bu1 g z))+(((val FourQ28LPay.r2 g z)*(s_bu2 g z))+(((val FourQ28LPay.r3 g z)*(s_bu3 g z))+(((val FourQ28LPay.r4 g z)*(s_bu4 g z))+(((val FourQ28LPay.r5 g z)*(s_bu5 g z))+(((val FourQ28LPay.r6 g z)*(s_bu6 g z))+(((val FourQ28LPay.r7 g z)*(s_bu7 g z))+(((val FourQ28LPay.r8 g z)*(s_bu8 g z))+(((val FourQ28LPay.r9 g z)*(s_bu9 g z))+0))))))))))
theorem h_bRear3 (g z : K) (p : Point cs g z) : val D28R.v_root g z=s_bRear3 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bRear3).symm
  simpa only [s_bRear3,r_bRear3,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,h_bu1 g z p,h_bu2 g z p,h_bu3 g z p,h_bu4 g z p,h_bu5 g z p,h_bu6 g z p,h_bu7 g z p,h_bu8 g z p,h_bu9 g z p] using v

def r_bRear4 : Form:=(together (prod lawC FourQ28LPay.r0 (castP [0])) (together (prod lawC FourQ28LPay.r1 v_bv1) (together (prod lawC FourQ28LPay.r2 v_bv2) (together (prod lawC FourQ28LPay.r3 v_bv3) (together (prod lawC FourQ28LPay.r4 v_bv4) (together (prod lawC FourQ28LPay.r5 v_bv5) (together (prod lawC FourQ28LPay.r6 v_bv6) (together (prod lawC FourQ28LPay.r7 v_bv7) (together (prod lawC FourQ28LPay.r8 v_bv8) (together (prod lawC FourQ28LPay.r9 v_bv9) (castP [0])))))))))))
set_option exponentiation.threshold 4096 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bRear4 : check (poly cs) 3683 27 r_bRear4 (castP [0])=true:=by decide
def s_bRear4 (g z : K) : K:=(((val FourQ28LPay.r0 g z)*0)+(((val FourQ28LPay.r1 g z)*(s_bv1 g z))+(((val FourQ28LPay.r2 g z)*(s_bv2 g z))+(((val FourQ28LPay.r3 g z)*(s_bv3 g z))+(((val FourQ28LPay.r4 g z)*(s_bv4 g z))+(((val FourQ28LPay.r5 g z)*(s_bv5 g z))+(((val FourQ28LPay.r6 g z)*(s_bv6 g z))+(((val FourQ28LPay.r7 g z)*(s_bv7 g z))+(((val FourQ28LPay.r8 g z)*(s_bv8 g z))+(((val FourQ28LPay.r9 g z)*(s_bv9 g z))+0))))))))))
theorem h_bRear4 (g z : K) (p : Point cs g z) : val (castP [0]) g z=s_bRear4 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bRear4).symm
  simpa only [s_bRear4,r_bRear4,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,h_bv1 g z p,h_bv2 g z p,h_bv3 g z p,h_bv4 g z p,h_bv5 g z p,h_bv6 g z p,h_bv7 g z p,h_bv8 g z p,h_bv9 g z p] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
