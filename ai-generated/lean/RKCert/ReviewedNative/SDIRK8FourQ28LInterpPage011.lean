module

public import RKCert.ReviewedNative.SDIRK8FourQ28LInterpPage010

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_fv10 : Form:=(together v_fu9 (prod lawC v_fsum v_fv9))
set_option exponentiation.threshold 4096 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fv10 : check (poly cs) 2252 1 r_fv10 v_fv10=true:=by decide
def s_fv10 (g z : K) : K:=((s_fu9 g z)+((s_fsum g z)*(s_fv9 g z)))
theorem h_fv10 (g z : K) (p : Point cs g z) : val v_fv10 g z=s_fv10 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fv10).symm
  simpa only [s_fv10,r_fv10,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_fu9 g z p,h_fsum g z p,h_fv9 g z p] using v

def r_fHull0 : Form:=(together (prod lawC FourQ28LPay.p0 (castP [1])) (together (prod lawC FourQ28LPay.p1 v_fp0_1) (together (prod lawC FourQ28LPay.p2 v_fp0_2) (together (prod lawC FourQ28LPay.p3 v_fp0_3) (together (prod lawC FourQ28LPay.p4 v_fp0_4) (together (prod lawC FourQ28LPay.p5 v_fp0_5) (together (prod lawC FourQ28LPay.p6 v_fp0_6) (together (prod lawC FourQ28LPay.p7 v_fp0_7) (together (prod lawC FourQ28LPay.p8 v_fp0_8) (together (prod lawC FourQ28LPay.p9 v_fp0_9) (together (prod lawC (castP [1]) v_fp0_10) (castP [0]))))))))))))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fHull0 : check (poly cs) 686 8 r_fHull0 (castP [0])=true:=by decide
def s_fHull0 (g z : K) : K:=(((val FourQ28LPay.p0 g z)*1)+(((val FourQ28LPay.p1 g z)*(s_fp0_1 g z))+(((val FourQ28LPay.p2 g z)*(s_fp0_2 g z))+(((val FourQ28LPay.p3 g z)*(s_fp0_3 g z))+(((val FourQ28LPay.p4 g z)*(s_fp0_4 g z))+(((val FourQ28LPay.p5 g z)*(s_fp0_5 g z))+(((val FourQ28LPay.p6 g z)*(s_fp0_6 g z))+(((val FourQ28LPay.p7 g z)*(s_fp0_7 g z))+(((val FourQ28LPay.p8 g z)*(s_fp0_8 g z))+(((val FourQ28LPay.p9 g z)*(s_fp0_9 g z))+((1*(s_fp0_10 g z))+0)))))))))))
theorem h_fHull0 (g z : K) (p : Point cs g z) : val (castP [0]) g z=s_fHull0 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fHull0).symm
  simpa only [s_fHull0,r_fHull0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,h_fp0_1 g z p,h_fp0_2 g z p,h_fp0_3 g z p,h_fp0_4 g z p,h_fp0_5 g z p,h_fp0_6 g z p,h_fp0_7 g z p,h_fp0_8 g z p,h_fp0_9 g z p,h_fp0_10 g z p] using v

def r_fHull1 : Form:=(together (prod lawC FourQ28LPay.p0 (castP [1])) (together (prod lawC FourQ28LPay.p1 v_fp1_1) (together (prod lawC FourQ28LPay.p2 v_fp1_2) (together (prod lawC FourQ28LPay.p3 v_fp1_3) (together (prod lawC FourQ28LPay.p4 v_fp1_4) (together (prod lawC FourQ28LPay.p5 v_fp1_5) (together (prod lawC FourQ28LPay.p6 v_fp1_6) (together (prod lawC FourQ28LPay.p7 v_fp1_7) (together (prod lawC FourQ28LPay.p8 v_fp1_8) (together (prod lawC FourQ28LPay.p9 v_fp1_9) (together (prod lawC (castP [1]) v_fp1_10) (castP [0]))))))))))))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fHull1 : check (poly cs) 830 27 r_fHull1 (castP [0])=true:=by decide
def s_fHull1 (g z : K) : K:=(((val FourQ28LPay.p0 g z)*1)+(((val FourQ28LPay.p1 g z)*(s_fp1_1 g z))+(((val FourQ28LPay.p2 g z)*(s_fp1_2 g z))+(((val FourQ28LPay.p3 g z)*(s_fp1_3 g z))+(((val FourQ28LPay.p4 g z)*(s_fp1_4 g z))+(((val FourQ28LPay.p5 g z)*(s_fp1_5 g z))+(((val FourQ28LPay.p6 g z)*(s_fp1_6 g z))+(((val FourQ28LPay.p7 g z)*(s_fp1_7 g z))+(((val FourQ28LPay.p8 g z)*(s_fp1_8 g z))+(((val FourQ28LPay.p9 g z)*(s_fp1_9 g z))+((1*(s_fp1_10 g z))+0)))))))))))
theorem h_fHull1 (g z : K) (p : Point cs g z) : val (castP [0]) g z=s_fHull1 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fHull1).symm
  simpa only [s_fHull1,r_fHull1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,h_fp1_1 g z p,h_fp1_2 g z p,h_fp1_3 g z p,h_fp1_4 g z p,h_fp1_5 g z p,h_fp1_6 g z p,h_fp1_7 g z p,h_fp1_8 g z p,h_fp1_9 g z p,h_fp1_10 g z p] using v

def r_fHull2 : Form:=(together (prod lawC FourQ28LPay.p0 (castP [1])) (together (prod lawC FourQ28LPay.p1 v_fp2_1) (together (prod lawC FourQ28LPay.p2 v_fp2_2) (together (prod lawC FourQ28LPay.p3 v_fp2_3) (together (prod lawC FourQ28LPay.p4 v_fp2_4) (together (prod lawC FourQ28LPay.p5 v_fp2_5) (together (prod lawC FourQ28LPay.p6 v_fp2_6) (together (prod lawC FourQ28LPay.p7 v_fp2_7) (together (prod lawC FourQ28LPay.p8 v_fp2_8) (together (prod lawC FourQ28LPay.p9 v_fp2_9) (together (prod lawC (castP [1]) v_fp2_10) (castP [0]))))))))))))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fHull2 : check (poly cs) 826 27 r_fHull2 (castP [0])=true:=by decide
def s_fHull2 (g z : K) : K:=(((val FourQ28LPay.p0 g z)*1)+(((val FourQ28LPay.p1 g z)*(s_fp2_1 g z))+(((val FourQ28LPay.p2 g z)*(s_fp2_2 g z))+(((val FourQ28LPay.p3 g z)*(s_fp2_3 g z))+(((val FourQ28LPay.p4 g z)*(s_fp2_4 g z))+(((val FourQ28LPay.p5 g z)*(s_fp2_5 g z))+(((val FourQ28LPay.p6 g z)*(s_fp2_6 g z))+(((val FourQ28LPay.p7 g z)*(s_fp2_7 g z))+(((val FourQ28LPay.p8 g z)*(s_fp2_8 g z))+(((val FourQ28LPay.p9 g z)*(s_fp2_9 g z))+((1*(s_fp2_10 g z))+0)))))))))))
theorem h_fHull2 (g z : K) (p : Point cs g z) : val (castP [0]) g z=s_fHull2 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fHull2).symm
  simpa only [s_fHull2,r_fHull2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,h_fp2_1 g z p,h_fp2_2 g z p,h_fp2_3 g z p,h_fp2_4 g z p,h_fp2_5 g z p,h_fp2_6 g z p,h_fp2_7 g z p,h_fp2_8 g z p,h_fp2_9 g z p,h_fp2_10 g z p] using v

def r_fHull3 : Form:=(together (prod lawC FourQ28LPay.p0 (castP [1])) (together (prod lawC FourQ28LPay.p1 v_fu1) (together (prod lawC FourQ28LPay.p2 v_fu2) (together (prod lawC FourQ28LPay.p3 v_fu3) (together (prod lawC FourQ28LPay.p4 v_fu4) (together (prod lawC FourQ28LPay.p5 v_fu5) (together (prod lawC FourQ28LPay.p6 v_fu6) (together (prod lawC FourQ28LPay.p7 v_fu7) (together (prod lawC FourQ28LPay.p8 v_fu8) (together (prod lawC FourQ28LPay.p9 v_fu9) (together (prod lawC (castP [1]) v_fu10) (castP [0]))))))))))))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fHull3 : check (poly cs) 1588 27 r_fHull3 (castP [0])=true:=by decide
def s_fHull3 (g z : K) : K:=(((val FourQ28LPay.p0 g z)*1)+(((val FourQ28LPay.p1 g z)*(s_fu1 g z))+(((val FourQ28LPay.p2 g z)*(s_fu2 g z))+(((val FourQ28LPay.p3 g z)*(s_fu3 g z))+(((val FourQ28LPay.p4 g z)*(s_fu4 g z))+(((val FourQ28LPay.p5 g z)*(s_fu5 g z))+(((val FourQ28LPay.p6 g z)*(s_fu6 g z))+(((val FourQ28LPay.p7 g z)*(s_fu7 g z))+(((val FourQ28LPay.p8 g z)*(s_fu8 g z))+(((val FourQ28LPay.p9 g z)*(s_fu9 g z))+((1*(s_fu10 g z))+0)))))))))))
theorem h_fHull3 (g z : K) (p : Point cs g z) : val (castP [0]) g z=s_fHull3 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fHull3).symm
  simpa only [s_fHull3,r_fHull3,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,h_fu1 g z p,h_fu2 g z p,h_fu3 g z p,h_fu4 g z p,h_fu5 g z p,h_fu6 g z p,h_fu7 g z p,h_fu8 g z p,h_fu9 g z p,h_fu10 g z p] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
