module

public import RKCert.ReviewedNative.SDIRK8FourQ28LInterpPage024

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_bu10 : Form:=(prod lawC v_bterm v_bv9)
set_option exponentiation.threshold 4096 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bu10 : check (poly cs) 2915 27 r_bu10 v_bu10=true:=by decide
def s_bu10 (g z : K) : K:=((s_bterm g z)*(s_bv9 g z))
theorem h_bu10 (g z : K) (p : Point cs g z) : val v_bu10 g z=s_bu10 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bu10).symm
  simpa only [s_bu10,r_bu10,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bterm g z p,h_bv9 g z p] using v

def r_bv10 : Form:=(together v_bu9 (prod lawC v_bsum v_bv9))
set_option exponentiation.threshold 4096 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bv10 : check (poly cs) 2263 1 r_bv10 v_bv10=true:=by decide
def s_bv10 (g z : K) : K:=((s_bu9 g z)+((s_bsum g z)*(s_bv9 g z)))
theorem h_bv10 (g z : K) (p : Point cs g z) : val v_bv10 g z=s_bv10 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bv10).symm
  simpa only [s_bv10,r_bv10,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bu9 g z p,h_bsum g z p,h_bv9 g z p] using v

def r_bHull0 : Form:=(together (prod lawC FourQ28LPay.p0 (castP [1])) (together (prod lawC FourQ28LPay.p1 v_bp0_1) (together (prod lawC FourQ28LPay.p2 v_bp0_2) (together (prod lawC FourQ28LPay.p3 v_bp0_3) (together (prod lawC FourQ28LPay.p4 v_bp0_4) (together (prod lawC FourQ28LPay.p5 v_bp0_5) (together (prod lawC FourQ28LPay.p6 v_bp0_6) (together (prod lawC FourQ28LPay.p7 v_bp0_7) (together (prod lawC FourQ28LPay.p8 v_bp0_8) (together (prod lawC FourQ28LPay.p9 v_bp0_9) (together (prod lawC (castP [1]) v_bp0_10) (castP [0]))))))))))))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bHull0 : check (poly cs) 691 8 r_bHull0 (castP [0])=true:=by decide
def s_bHull0 (g z : K) : K:=(((val FourQ28LPay.p0 g z)*1)+(((val FourQ28LPay.p1 g z)*(s_bp0_1 g z))+(((val FourQ28LPay.p2 g z)*(s_bp0_2 g z))+(((val FourQ28LPay.p3 g z)*(s_bp0_3 g z))+(((val FourQ28LPay.p4 g z)*(s_bp0_4 g z))+(((val FourQ28LPay.p5 g z)*(s_bp0_5 g z))+(((val FourQ28LPay.p6 g z)*(s_bp0_6 g z))+(((val FourQ28LPay.p7 g z)*(s_bp0_7 g z))+(((val FourQ28LPay.p8 g z)*(s_bp0_8 g z))+(((val FourQ28LPay.p9 g z)*(s_bp0_9 g z))+((1*(s_bp0_10 g z))+0)))))))))))
theorem h_bHull0 (g z : K) (p : Point cs g z) : val (castP [0]) g z=s_bHull0 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bHull0).symm
  simpa only [s_bHull0,r_bHull0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,h_bp0_1 g z p,h_bp0_2 g z p,h_bp0_3 g z p,h_bp0_4 g z p,h_bp0_5 g z p,h_bp0_6 g z p,h_bp0_7 g z p,h_bp0_8 g z p,h_bp0_9 g z p,h_bp0_10 g z p] using v

def r_bHull1 : Form:=(together (prod lawC FourQ28LPay.p0 (castP [1])) (together (prod lawC FourQ28LPay.p1 v_bp1_1) (together (prod lawC FourQ28LPay.p2 v_bp1_2) (together (prod lawC FourQ28LPay.p3 v_bp1_3) (together (prod lawC FourQ28LPay.p4 v_bp1_4) (together (prod lawC FourQ28LPay.p5 v_bp1_5) (together (prod lawC FourQ28LPay.p6 v_bp1_6) (together (prod lawC FourQ28LPay.p7 v_bp1_7) (together (prod lawC FourQ28LPay.p8 v_bp1_8) (together (prod lawC FourQ28LPay.p9 v_bp1_9) (together (prod lawC (castP [1]) v_bp1_10) (castP [0]))))))))))))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bHull1 : check (poly cs) 832 27 r_bHull1 (castP [0])=true:=by decide
def s_bHull1 (g z : K) : K:=(((val FourQ28LPay.p0 g z)*1)+(((val FourQ28LPay.p1 g z)*(s_bp1_1 g z))+(((val FourQ28LPay.p2 g z)*(s_bp1_2 g z))+(((val FourQ28LPay.p3 g z)*(s_bp1_3 g z))+(((val FourQ28LPay.p4 g z)*(s_bp1_4 g z))+(((val FourQ28LPay.p5 g z)*(s_bp1_5 g z))+(((val FourQ28LPay.p6 g z)*(s_bp1_6 g z))+(((val FourQ28LPay.p7 g z)*(s_bp1_7 g z))+(((val FourQ28LPay.p8 g z)*(s_bp1_8 g z))+(((val FourQ28LPay.p9 g z)*(s_bp1_9 g z))+((1*(s_bp1_10 g z))+0)))))))))))
theorem h_bHull1 (g z : K) (p : Point cs g z) : val (castP [0]) g z=s_bHull1 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bHull1).symm
  simpa only [s_bHull1,r_bHull1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,h_bp1_1 g z p,h_bp1_2 g z p,h_bp1_3 g z p,h_bp1_4 g z p,h_bp1_5 g z p,h_bp1_6 g z p,h_bp1_7 g z p,h_bp1_8 g z p,h_bp1_9 g z p,h_bp1_10 g z p] using v

def r_bHull2 : Form:=(together (prod lawC FourQ28LPay.p0 (castP [1])) (together (prod lawC FourQ28LPay.p1 v_bp2_1) (together (prod lawC FourQ28LPay.p2 v_bp2_2) (together (prod lawC FourQ28LPay.p3 v_bp2_3) (together (prod lawC FourQ28LPay.p4 v_bp2_4) (together (prod lawC FourQ28LPay.p5 v_bp2_5) (together (prod lawC FourQ28LPay.p6 v_bp2_6) (together (prod lawC FourQ28LPay.p7 v_bp2_7) (together (prod lawC FourQ28LPay.p8 v_bp2_8) (together (prod lawC FourQ28LPay.p9 v_bp2_9) (together (prod lawC (castP [1]) v_bp2_10) (castP [0]))))))))))))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bHull2 : check (poly cs) 826 27 r_bHull2 (castP [0])=true:=by decide
def s_bHull2 (g z : K) : K:=(((val FourQ28LPay.p0 g z)*1)+(((val FourQ28LPay.p1 g z)*(s_bp2_1 g z))+(((val FourQ28LPay.p2 g z)*(s_bp2_2 g z))+(((val FourQ28LPay.p3 g z)*(s_bp2_3 g z))+(((val FourQ28LPay.p4 g z)*(s_bp2_4 g z))+(((val FourQ28LPay.p5 g z)*(s_bp2_5 g z))+(((val FourQ28LPay.p6 g z)*(s_bp2_6 g z))+(((val FourQ28LPay.p7 g z)*(s_bp2_7 g z))+(((val FourQ28LPay.p8 g z)*(s_bp2_8 g z))+(((val FourQ28LPay.p9 g z)*(s_bp2_9 g z))+((1*(s_bp2_10 g z))+0)))))))))))
theorem h_bHull2 (g z : K) (p : Point cs g z) : val (castP [0]) g z=s_bHull2 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bHull2).symm
  simpa only [s_bHull2,r_bHull2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,h_bp2_1 g z p,h_bp2_2 g z p,h_bp2_3 g z p,h_bp2_4 g z p,h_bp2_5 g z p,h_bp2_6 g z p,h_bp2_7 g z p,h_bp2_8 g z p,h_bp2_9 g z p,h_bp2_10 g z p] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
