module

public import RKCert.ReviewedNative.SDIRK8FourQ28ZInterpPage011

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28ZInterp
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_fHull4 : Form:=(together (prod lawC FourQ28ZPay.p0 (castP [0])) (together (prod lawC FourQ28ZPay.p1 v_fv1) (together (prod lawC FourQ28ZPay.p2 v_fv2) (together (prod lawC FourQ28ZPay.p3 v_fv3) (together (prod lawC FourQ28ZPay.p4 v_fv4) (together (prod lawC FourQ28ZPay.p5 v_fv5) (together (prod lawC FourQ28ZPay.p6 v_fv6) (together (prod lawC FourQ28ZPay.p7 v_fv7) (together (prod lawC FourQ28ZPay.p8 v_fv8) (together (prod lawC FourQ28ZPay.p9 v_fv9) (together (prod lawC (castP [1]) v_fv10) (castP [0]))))))))))))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fHull4 : check (poly cs) 1334 27 r_fHull4 (castP [0])=true:=by decide
def s_fHull4 (g z : K) : K:=(((val FourQ28ZPay.p0 g z)*0)+(((val FourQ28ZPay.p1 g z)*(s_fv1 g z))+(((val FourQ28ZPay.p2 g z)*(s_fv2 g z))+(((val FourQ28ZPay.p3 g z)*(s_fv3 g z))+(((val FourQ28ZPay.p4 g z)*(s_fv4 g z))+(((val FourQ28ZPay.p5 g z)*(s_fv5 g z))+(((val FourQ28ZPay.p6 g z)*(s_fv6 g z))+(((val FourQ28ZPay.p7 g z)*(s_fv7 g z))+(((val FourQ28ZPay.p8 g z)*(s_fv8 g z))+(((val FourQ28ZPay.p9 g z)*(s_fv9 g z))+((1*(s_fv10 g z))+0)))))))))))
theorem h_fHull4 (g z : K) (p : Point cs g z) : val (castP [0]) g z=s_fHull4 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fHull4).symm
  simpa only [s_fHull4,r_fHull4,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,h_fv1 g z p,h_fv2 g z p,h_fv3 g z p,h_fv4 g z p,h_fv5 g z p,h_fv6 g z p,h_fv7 g z p,h_fv8 g z p,h_fv9 g z p,h_fv10 g z p] using v

def r_fFront0 : Form:=(together (prod lawC FourQ28ZPay.e0 (castP [1])) (together (prod lawC FourQ28ZPay.e1 v_fp0_1) (together (prod lawC FourQ28ZPay.e2 v_fp0_2) (together (prod lawC FourQ28ZPay.e3 v_fp0_3) (together (prod lawC FourQ28ZPay.e4 v_fp0_4) (together (prod lawC FourQ28ZPay.e5 v_fp0_5) (together (prod lawC FourQ28ZPay.e6 v_fp0_6) (together (prod lawC FourQ28ZPay.e7 v_fp0_7) (together (prod lawC FourQ28ZPay.e8 v_fp0_8) (together (prod lawC FourQ28ZPay.e9 v_fp0_9) (castP [0])))))))))))
set_option exponentiation.threshold 4096 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fFront0 : check (poly cs) 3247 9 r_fFront0 v_fg2=true:=by decide
def s_fFront0 (g z : K) : K:=(((val FourQ28ZPay.e0 g z)*1)+(((val FourQ28ZPay.e1 g z)*(s_fp0_1 g z))+(((val FourQ28ZPay.e2 g z)*(s_fp0_2 g z))+(((val FourQ28ZPay.e3 g z)*(s_fp0_3 g z))+(((val FourQ28ZPay.e4 g z)*(s_fp0_4 g z))+(((val FourQ28ZPay.e5 g z)*(s_fp0_5 g z))+(((val FourQ28ZPay.e6 g z)*(s_fp0_6 g z))+(((val FourQ28ZPay.e7 g z)*(s_fp0_7 g z))+(((val FourQ28ZPay.e8 g z)*(s_fp0_8 g z))+(((val FourQ28ZPay.e9 g z)*(s_fp0_9 g z))+0))))))))))
theorem h_fFront0 (g z : K) (p : Point cs g z) : val v_fg2 g z=s_fFront0 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fFront0).symm
  simpa only [s_fFront0,r_fFront0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,h_fp0_1 g z p,h_fp0_2 g z p,h_fp0_3 g z p,h_fp0_4 g z p,h_fp0_5 g z p,h_fp0_6 g z p,h_fp0_7 g z p,h_fp0_8 g z p,h_fp0_9 g z p] using v

def r_fFront1 : Form:=(together (prod lawC FourQ28ZPay.e0 (castP [1])) (together (prod lawC FourQ28ZPay.e1 v_fp1_1) (together (prod lawC FourQ28ZPay.e2 v_fp1_2) (together (prod lawC FourQ28ZPay.e3 v_fp1_3) (together (prod lawC FourQ28ZPay.e4 v_fp1_4) (together (prod lawC FourQ28ZPay.e5 v_fp1_5) (together (prod lawC FourQ28ZPay.e6 v_fp1_6) (together (prod lawC FourQ28ZPay.e7 v_fp1_7) (together (prod lawC FourQ28ZPay.e8 v_fp1_8) (together (prod lawC FourQ28ZPay.e9 v_fp1_9) (castP [0])))))))))))
set_option exponentiation.threshold 4096 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fFront1 : check (poly cs) 3649 27 r_fFront1 FourQ28ZPay.fq2=true:=by decide
def s_fFront1 (g z : K) : K:=(((val FourQ28ZPay.e0 g z)*1)+(((val FourQ28ZPay.e1 g z)*(s_fp1_1 g z))+(((val FourQ28ZPay.e2 g z)*(s_fp1_2 g z))+(((val FourQ28ZPay.e3 g z)*(s_fp1_3 g z))+(((val FourQ28ZPay.e4 g z)*(s_fp1_4 g z))+(((val FourQ28ZPay.e5 g z)*(s_fp1_5 g z))+(((val FourQ28ZPay.e6 g z)*(s_fp1_6 g z))+(((val FourQ28ZPay.e7 g z)*(s_fp1_7 g z))+(((val FourQ28ZPay.e8 g z)*(s_fp1_8 g z))+(((val FourQ28ZPay.e9 g z)*(s_fp1_9 g z))+0))))))))))
theorem h_fFront1 (g z : K) (p : Point cs g z) : val FourQ28ZPay.fq2 g z=s_fFront1 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fFront1).symm
  simpa only [s_fFront1,r_fFront1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,h_fp1_1 g z p,h_fp1_2 g z p,h_fp1_3 g z p,h_fp1_4 g z p,h_fp1_5 g z p,h_fp1_6 g z p,h_fp1_7 g z p,h_fp1_8 g z p,h_fp1_9 g z p] using v

def r_fFront2 : Form:=(together (prod lawC FourQ28ZPay.e0 (castP [1])) (together (prod lawC FourQ28ZPay.e1 v_fp2_1) (together (prod lawC FourQ28ZPay.e2 v_fp2_2) (together (prod lawC FourQ28ZPay.e3 v_fp2_3) (together (prod lawC FourQ28ZPay.e4 v_fp2_4) (together (prod lawC FourQ28ZPay.e5 v_fp2_5) (together (prod lawC FourQ28ZPay.e6 v_fp2_6) (together (prod lawC FourQ28ZPay.e7 v_fp2_7) (together (prod lawC FourQ28ZPay.e8 v_fp2_8) (together (prod lawC FourQ28ZPay.e9 v_fp2_9) (castP [0])))))))))))
set_option exponentiation.threshold 4096 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fFront2 : check (poly cs) 3556 27 r_fFront2 FourQ28ZPay.fq3=true:=by decide
def s_fFront2 (g z : K) : K:=(((val FourQ28ZPay.e0 g z)*1)+(((val FourQ28ZPay.e1 g z)*(s_fp2_1 g z))+(((val FourQ28ZPay.e2 g z)*(s_fp2_2 g z))+(((val FourQ28ZPay.e3 g z)*(s_fp2_3 g z))+(((val FourQ28ZPay.e4 g z)*(s_fp2_4 g z))+(((val FourQ28ZPay.e5 g z)*(s_fp2_5 g z))+(((val FourQ28ZPay.e6 g z)*(s_fp2_6 g z))+(((val FourQ28ZPay.e7 g z)*(s_fp2_7 g z))+(((val FourQ28ZPay.e8 g z)*(s_fp2_8 g z))+(((val FourQ28ZPay.e9 g z)*(s_fp2_9 g z))+0))))))))))
theorem h_fFront2 (g z : K) (p : Point cs g z) : val FourQ28ZPay.fq3 g z=s_fFront2 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fFront2).symm
  simpa only [s_fFront2,r_fFront2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,h_fp2_1 g z p,h_fp2_2 g z p,h_fp2_3 g z p,h_fp2_4 g z p,h_fp2_5 g z p,h_fp2_6 g z p,h_fp2_7 g z p,h_fp2_8 g z p,h_fp2_9 g z p] using v

def r_fFront3 : Form:=(together (prod lawC FourQ28ZPay.e0 (castP [1])) (together (prod lawC FourQ28ZPay.e1 v_fu1) (together (prod lawC FourQ28ZPay.e2 v_fu2) (together (prod lawC FourQ28ZPay.e3 v_fu3) (together (prod lawC FourQ28ZPay.e4 v_fu4) (together (prod lawC FourQ28ZPay.e5 v_fu5) (together (prod lawC FourQ28ZPay.e6 v_fu6) (together (prod lawC FourQ28ZPay.e7 v_fu7) (together (prod lawC FourQ28ZPay.e8 v_fu8) (together (prod lawC FourQ28ZPay.e9 v_fu9) (castP [0])))))))))))
set_option exponentiation.threshold 8192 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fFront3 : check (poly cs) 4718 27 r_fFront3 D28F.v_root=true:=by decide
def s_fFront3 (g z : K) : K:=(((val FourQ28ZPay.e0 g z)*1)+(((val FourQ28ZPay.e1 g z)*(s_fu1 g z))+(((val FourQ28ZPay.e2 g z)*(s_fu2 g z))+(((val FourQ28ZPay.e3 g z)*(s_fu3 g z))+(((val FourQ28ZPay.e4 g z)*(s_fu4 g z))+(((val FourQ28ZPay.e5 g z)*(s_fu5 g z))+(((val FourQ28ZPay.e6 g z)*(s_fu6 g z))+(((val FourQ28ZPay.e7 g z)*(s_fu7 g z))+(((val FourQ28ZPay.e8 g z)*(s_fu8 g z))+(((val FourQ28ZPay.e9 g z)*(s_fu9 g z))+0))))))))))
theorem h_fFront3 (g z : K) (p : Point cs g z) : val D28F.v_root g z=s_fFront3 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fFront3).symm
  simpa only [s_fFront3,r_fFront3,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,h_fu1 g z p,h_fu2 g z p,h_fu3 g z p,h_fu4 g z p,h_fu5 g z p,h_fu6 g z p,h_fu7 g z p,h_fu8 g z p,h_fu9 g z p] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28ZInterp
