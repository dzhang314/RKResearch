module

public import RKCert.ReviewedNative.SDIRK8DonorFitD28RPage04

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.D28R
open QuadraticPackedRead IntegerPolyRootReplay AffineJet TwoSiteSquare
def r_my : Form:=(minus (plus (minus v_m4 (prod lawC (plus (smul 2 v_g) v_h) v_m3)) (prod lawC (minus (plus (prod lawC (smul 2 v_g) v_h) (castP [0])) (pw lawC v_g 2)) v_m2)) (prod lawC (prod lawC (minus (castP [0]) (pw lawC v_g 2)) v_h) v_m1))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ck_my : check (poly cs) 513 29 r_my v_my=true:=by decide
theorem h_my {K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :
    val v_my g z=Program.my (chart cs rr g z) := by
  have e:=reflect_eq _ _ _ g z p.base ck_my
  simpa only [r_my,Program.my,plus_val,minus_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,pw_val _ _ 3 _ _ p.upper,pw_val _ _ 4 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_zero,Int.cast_one,h_g g z p,h_h g z p,h_m1 g z p,h_m2 g z p,h_m3 g z p,h_m4 g z p] using e.symm

def r_ux : Form:=(minus v_m2 (prod lawC v_j v_m1))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ck_ux : check (poly cs) 354 27 r_ux v_ux=true:=by decide
theorem h_ux {K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :
    val v_ux g z=Program.ux (chart cs rr g z) := by
  have e:=reflect_eq _ _ _ g z p.base ck_ux
  simpa only [r_ux,Program.ux,plus_val,minus_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,pw_val _ _ 3 _ _ p.upper,pw_val _ _ 4 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_zero,Int.cast_one,h_j g z p,h_m1 g z p,h_m2 g z p] using e.symm

def r_uy : Form:=(minus v_m2 (prod lawC v_h v_m1))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ck_uy : check (poly cs) 353 27 r_uy v_uy=true:=by decide
theorem h_uy {K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :
    val v_uy g z=Program.uy (chart cs rr g z) := by
  have e:=reflect_eq _ _ _ g z p.base ck_uy
  simpa only [r_uy,Program.uy,plus_val,minus_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,pw_val _ _ 3 _ _ p.upper,pw_val _ _ 4 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_zero,Int.cast_one,h_h g z p,h_m1 g z p,h_m2 g z p] using e.symm

def r_dx : Form:=(prod lawC (prod lawC v_h (minus (plus (minus (pw lawC v_h 2) (prod lawC (smul 2 v_g) v_h)) (castP [0])) (pw lawC v_g 2))) (minus v_h v_j))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ck_dx : check (poly cs) 687 81 r_dx v_dx=true:=by decide
theorem h_dx {K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :
    val v_dx g z=Program.dx (chart cs rr g z) := by
  have e:=reflect_eq _ _ _ g z p.base ck_dx
  simpa only [r_dx,Program.dx,plus_val,minus_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,pw_val _ _ 3 _ _ p.upper,pw_val _ _ 4 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_zero,Int.cast_one,h_g g z p,h_h g z p,h_j g z p] using e.symm

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.D28R
