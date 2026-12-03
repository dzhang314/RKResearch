module

public import RKCert.ReviewedNative.SDIRK8DonorFitD28RPage03

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.D28R
open QuadraticPackedRead IntegerPolyRootReplay AffineJet TwoSiteSquare
def r_w : Form:=(plus (prod lawC (pw lawC v_gap 2) v_sq) (prod lawC (smul 4 v_gap) (plus (prod lawC v_kh v_wa) (prod lawC v_kj v_wb))))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ck_w : check (poly cs) 667 54 r_w v_w=true:=by decide
theorem h_w {K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :
    val v_w g z=Program.w (chart cs rr g z) := by
  have e:=reflect_eq _ _ _ g z p.base ck_w
  simpa only [r_w,Program.w,plus_val,minus_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,pw_val _ _ 3 _ _ p.upper,pw_val _ _ 4 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_zero,Int.cast_one,h_gap g z p,h_kh g z p,h_kj g z p,h_sq g z p,h_wa g z p,h_wb g z p] using e.symm

def r_ca : Form:=(smul 4 (pw lawC v_wa 2))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ck_ca : check (poly cs) 298 27 r_ca v_ca=true:=by decide
theorem h_ca {K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :
    val v_ca g z=Program.ca (chart cs rr g z) := by
  have e:=reflect_eq _ _ _ g z p.base ck_ca
  simpa only [r_ca,Program.ca,plus_val,minus_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,pw_val _ _ 3 _ _ p.upper,pw_val _ _ 4 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_zero,Int.cast_one,h_wa g z p] using e.symm

def r_cb : Form:=(smul 4 (pw lawC v_wb 2))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ck_cb : check (poly cs) 293 27 r_cb v_cb=true:=by decide
theorem h_cb {K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :
    val v_cb g z=Program.cb (chart cs rr g z) := by
  have e:=reflect_eq _ _ _ g z p.base ck_cb
  simpa only [r_cb,Program.cb,plus_val,minus_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,pw_val _ _ 3 _ _ p.upper,pw_val _ _ 4 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_zero,Int.cast_one,h_wb g z p] using e.symm

def r_mx : Form:=(minus (plus (minus v_m4 (prod lawC (plus (smul 2 v_g) v_j) v_m3)) (prod lawC (minus (plus (prod lawC (smul 2 v_g) v_j) (castP [0])) (pw lawC v_g 2)) v_m2)) (prod lawC (prod lawC (minus (castP [0]) (pw lawC v_g 2)) v_j) v_m1))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ck_mx : check (poly cs) 514 29 r_mx v_mx=true:=by decide
theorem h_mx {K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :
    val v_mx g z=Program.mx (chart cs rr g z) := by
  have e:=reflect_eq _ _ _ g z p.base ck_mx
  simpa only [r_mx,Program.mx,plus_val,minus_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,pw_val _ _ 3 _ _ p.upper,pw_val _ _ 4 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_zero,Int.cast_one,h_g g z p,h_j g z p,h_m1 g z p,h_m2 g z p,h_m3 g z p,h_m4 g z p] using e.symm

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.D28R
