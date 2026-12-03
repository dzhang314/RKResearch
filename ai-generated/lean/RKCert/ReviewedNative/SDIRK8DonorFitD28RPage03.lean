module

public import RKCert.ReviewedNative.SDIRK8DonorFitD28RPage02

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.D28R
open QuadraticPackedRead IntegerPolyRootReplay AffineJet TwoSiteSquare
def r_wb : Form:=(minus (prod lawC v_h v_y0) v_y1)
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ck_wb : check (poly cs) 354 27 r_wb v_wb=true:=by decide
theorem h_wb {K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :
    val v_wb g z=Program.wb (chart cs rr g z) := by
  have e:=reflect_eq _ _ _ g z p.base ck_wb
  simpa only [r_wb,Program.wb,plus_val,minus_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,pw_val _ _ 3 _ _ p.upper,pw_val _ _ 4 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_zero,Int.cast_one,h_h g z p,h_y0 g z p,h_y1 g z p] using e.symm

def r_kh : Form:=(minus (plus (pw lawC v_g 2) (prod lawC (smul 2 v_g) v_h)) (pw lawC v_h 2))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ck_kh : check (poly cs) 364 27 r_kh v_kh=true:=by decide
theorem h_kh {K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :
    val v_kh g z=Program.kh (chart cs rr g z) := by
  have e:=reflect_eq _ _ _ g z p.base ck_kh
  simpa only [r_kh,Program.kh,plus_val,minus_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,pw_val _ _ 3 _ _ p.upper,pw_val _ _ 4 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_zero,Int.cast_one,h_g g z p,h_h g z p] using e.symm

def r_kj : Form:=(minus (plus (pw lawC v_g 2) (prod lawC (smul 2 v_g) v_j)) (pw lawC v_j 2))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ck_kj : check (poly cs) 363 27 r_kj v_kj=true:=by decide
theorem h_kj {K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :
    val v_kj g z=Program.kj (chart cs rr g z) := by
  have e:=reflect_eq _ _ _ g z p.base ck_kj
  simpa only [r_kj,Program.kj,plus_val,minus_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,pw_val _ _ 3 _ _ p.upper,pw_val _ _ 4 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_zero,Int.cast_one,h_g g z p,h_j g z p] using e.symm

def r_sq : Form:=(plus (plus (plus (minus v_m4 (prod lawC (smul 4 v_g) v_m3)) (prod lawC (smul 2 (pw lawC v_g 2)) v_m2)) (prod lawC (smul 4 (pw lawC v_g 3)) v_m1)) (prod lawC (pw lawC v_g 4) v_m0))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ck_sq : check (poly cs) 333 4 r_sq v_sq=true:=by decide
theorem h_sq {K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :
    val v_sq g z=Program.sq (chart cs rr g z) := by
  have e:=reflect_eq _ _ _ g z p.base ck_sq
  simpa only [r_sq,Program.sq,plus_val,minus_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,pw_val _ _ 3 _ _ p.upper,pw_val _ _ 4 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_zero,Int.cast_one,h_g g z p,h_m0 g z p,h_m1 g z p,h_m2 g z p,h_m3 g z p,h_m4 g z p] using e.symm

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.D28R
