module

public import RKCert.ReviewedNative.SDIRK8FourQ28LInterpPage013

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_fRear4 : Form:=(together (prod lawC FourQ28LPay.r0 (castP [0])) (together (prod lawC FourQ28LPay.r1 v_fv1) (together (prod lawC FourQ28LPay.r2 v_fv2) (together (prod lawC FourQ28LPay.r3 v_fv3) (together (prod lawC FourQ28LPay.r4 v_fv4) (together (prod lawC FourQ28LPay.r5 v_fv5) (together (prod lawC FourQ28LPay.r6 v_fv6) (together (prod lawC FourQ28LPay.r7 v_fv7) (together (prod lawC FourQ28LPay.r8 v_fv8) (together (prod lawC FourQ28LPay.r9 v_fv9) (castP [0])))))))))))
set_option exponentiation.threshold 4096 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_fRear4 : check (poly cs) 3679 27 r_fRear4 (castP [0])=true:=by decide
def s_fRear4 (g z : K) : K:=(((val FourQ28LPay.r0 g z)*0)+(((val FourQ28LPay.r1 g z)*(s_fv1 g z))+(((val FourQ28LPay.r2 g z)*(s_fv2 g z))+(((val FourQ28LPay.r3 g z)*(s_fv3 g z))+(((val FourQ28LPay.r4 g z)*(s_fv4 g z))+(((val FourQ28LPay.r5 g z)*(s_fv5 g z))+(((val FourQ28LPay.r6 g z)*(s_fv6 g z))+(((val FourQ28LPay.r7 g z)*(s_fv7 g z))+(((val FourQ28LPay.r8 g z)*(s_fv8 g z))+(((val FourQ28LPay.r9 g z)*(s_fv9 g z))+0))))))))))
theorem h_fRear4 (g z : K) (p : Point cs g z) : val (castP [0]) g z=s_fRear4 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_fRear4).symm
  simpa only [s_fRear4,r_fRear4,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,h_fv1 g z p,h_fv2 g z p,h_fv3 g z p,h_fv4 g z p,h_fv5 g z p,h_fv6 g z p,h_fv7 g z p,h_fv8 g z p,h_fv9 g z p] using v

def r_bg2 : Form:=(pw lawC D28R.v_g 2)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bg2 : check (poly cs) 3 1 r_bg2 v_bg2=true:=by decide
def s_bg2 (g z : K) : K:=((Program.g (chart cs true g z))^2)
theorem h_bg2 (g z : K) (p : Point cs g z) : val v_bg2 g z=s_bg2 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bg2).symm
  simpa only [s_bg2,r_bg2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,D28R.h_g g z p] using v

def r_bsite0 : Form:=(minus (minus (castP [1]) D28R.v_g) (castP [0]))
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bsite0 : check (poly cs) 4 1 r_bsite0 v_bsite0=true:=by decide
def s_bsite0 (g z : K) : K:=((1-(Program.g (chart cs true g z)))-0)
theorem h_bsite0 (g z : K) (p : Point cs g z) : val v_bsite0 g z=s_bsite0 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bsite0).symm
  simpa only [s_bsite0,r_bsite0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,D28R.h_g g z p] using v

def r_bp0_1 : Form:=(prod lawC (castP [1]) v_bsite0)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bp0_1 : check (poly cs) 4 1 r_bp0_1 v_bp0_1=true:=by decide
def s_bp0_1 (g z : K) : K:=(1*(s_bsite0 g z))
theorem h_bp0_1 (g z : K) (p : Point cs g z) : val v_bp0_1 g z=s_bp0_1 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bp0_1).symm
  simpa only [s_bp0_1,r_bp0_1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,h_bsite0 g z p] using v

def r_bp0_2 : Form:=(prod lawC v_bp0_1 v_bsite0)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_bp0_2 : check (poly cs) 5 1 r_bp0_2 v_bp0_2=true:=by decide
def s_bp0_2 (g z : K) : K:=((s_bp0_1 g z)*(s_bsite0 g z))
theorem h_bp0_2 (g z : K) (p : Point cs g z) : val v_bp0_2 g z=s_bp0_2 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_bp0_2).symm
  simpa only [s_bp0_2,r_bp0_2,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_bp0_1 g z p,h_bsite0 g z p] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
