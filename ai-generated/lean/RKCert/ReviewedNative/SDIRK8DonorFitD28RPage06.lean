module

public import RKCert.ReviewedNative.SDIRK8DonorFitD28RPage05

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.D28R
open QuadraticPackedRead IntegerPolyRootReplay AffineJet TwoSiteSquare
def r_dy : Form:=(prod lawC (prod lawC v_j (minus (plus (minus (pw lawC v_j 2) (prod lawC (smul 2 v_g) v_j)) (castP [0])) (pw lawC v_g 2))) (minus v_j v_h))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ck_dy : check (poly cs) 683 81 r_dy v_dy=true:=by decide
theorem h_dy {K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :
    val v_dy g z=Program.dy (chart cs rr g z) := by
  have e:=reflect_eq _ _ _ g z p.base ck_dy
  simpa only [r_dy,Program.dy,plus_val,minus_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,pw_val _ _ 3 _ _ p.upper,pw_val _ _ 4 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_zero,Int.cast_one,h_g g z p,h_h g z p,h_j g z p] using e.symm

def r_vx : Form:=(prod lawC v_h (minus v_h v_j))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ck_vx : check (poly cs) 365 27 r_vx v_vx=true:=by decide
theorem h_vx {K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :
    val v_vx g z=Program.vx (chart cs rr g z) := by
  have e:=reflect_eq _ _ _ g z p.base ck_vx
  simpa only [r_vx,Program.vx,plus_val,minus_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,pw_val _ _ 3 _ _ p.upper,pw_val _ _ 4 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_zero,Int.cast_one,h_h g z p,h_j g z p] using e.symm

def r_vy : Form:=(prod lawC v_j (minus v_j v_h))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ck_vy : check (poly cs) 364 27 r_vy v_vy=true:=by decide
theorem h_vy {K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :
    val v_vy g z=Program.vy (chart cs rr g z) := by
  have e:=reflect_eq _ _ _ g z p.base ck_vy
  simpa only [r_vy,Program.vy,plus_val,minus_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,pw_val _ _ 3 _ _ p.upper,pw_val _ _ 4 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_zero,Int.cast_one,h_h g z p,h_j g z p] using e.symm

def r_fc : Form:=(plus (plus (prod lawC (prod lawC v_w v_mx) v_my) (prod lawC (prod lawC v_ca v_dx) v_my)) (prod lawC (prod lawC v_cb v_dy) v_mx))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ck_fc : check (poly cs) 636 54 r_fc v_fc=true:=by decide
theorem h_fc {K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :
    val v_fc g z=Program.fc (chart cs rr g z) := by
  have e:=reflect_eq _ _ _ g z p.base ck_fc
  simpa only [r_fc,Program.fc,plus_val,minus_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,pw_val _ _ 3 _ _ p.upper,pw_val _ _ 4 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_zero,Int.cast_one,h_ca g z p,h_cb g z p,h_dx g z p,h_dy g z p,h_mx g z p,h_my g z p,h_w g z p] using e.symm

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.D28R
