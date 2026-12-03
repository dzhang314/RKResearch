module

public import RKCert.ReviewedNative.SDIRK8DonorFitD28FPage06

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.D28F
open QuadraticPackedRead IntegerPolyRootReplay AffineJet TwoSiteSquare
def r_fl : Form:=(plus (plus (prod lawC v_w (plus (prod lawC v_ux v_my) (prod lawC v_mx v_uy))) (prod lawC v_ca (plus (prod lawC v_vx v_my) (prod lawC v_dx v_uy)))) (prod lawC v_cb (plus (prod lawC v_vy v_mx) (prod lawC v_dy v_ux))))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ck_fl : check (poly cs) 924 54 r_fl v_fl=true:=by decide
theorem h_fl {K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :
    val v_fl g z=Program.fl (chart cs rr g z) := by
  have e:=reflect_eq _ _ _ g z p.base ck_fl
  simpa only [r_fl,Program.fl,plus_val,minus_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,pw_val _ _ 3 _ _ p.upper,pw_val _ _ 4 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_zero,Int.cast_one,h_ca g z p,h_cb g z p,h_dx g z p,h_dy g z p,h_mx g z p,h_my g z p,h_ux g z p,h_uy g z p,h_vx g z p,h_vy g z p,h_w g z p] using e.symm

def r_fq : Form:=(plus (plus (prod lawC (prod lawC v_w v_ux) v_uy) (prod lawC (prod lawC v_ca v_vx) v_uy)) (prod lawC (prod lawC v_cb v_vy) v_ux))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ck_fq : check (poly cs) 661 54 r_fq v_fq=true:=by decide
theorem h_fq {K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :
    val v_fq g z=Program.fq (chart cs rr g z) := by
  have e:=reflect_eq _ _ _ g z p.base ck_fq
  simpa only [r_fq,Program.fq,plus_val,minus_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,pw_val _ _ 3 _ _ p.upper,pw_val _ _ 4 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_zero,Int.cast_one,h_ca g z p,h_cb g z p,h_ux g z p,h_uy g z p,h_vx g z p,h_vy g z p,h_w g z p] using e.symm

def r_rootpaid : Form:=(plus v_fl (prod lawC v_root v_fq))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ck_rootpaid : check (poly cs) 540 27 r_rootpaid v_rootpaid=true:=by decide

def r_rootunit : Form:=(prod lawC v_root v_rinv)
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ck_rootunit : check (poly cs) 820 27 r_rootunit v_rootunit=true:=by decide

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.D28F
