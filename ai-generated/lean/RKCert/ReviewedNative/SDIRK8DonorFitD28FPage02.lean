module

public import RKCert.ReviewedNative.SDIRK8DonorFitD28FPage01

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.D28F
open QuadraticPackedRead IntegerPolyRootReplay AffineJet TwoSiteSquare
def r_y0 : Form:=(moment cs rr .y0)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ck_y0 : check (poly cs) 253 9 r_y0 v_y0=true:=by decide
theorem h_y0 {K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :
    val v_y0 g z=Program.y0 (chart cs rr g z) := by
  have e:=reflect_eq _ _ _ g z p.base ck_y0
  exact e.symm.trans (moment_val cs rr g z p .y0)

def r_y1 : Form:=(moment cs rr .y1)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ck_y1 : check (poly cs) 251 10 r_y1 v_y1=true:=by decide
theorem h_y1 {K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :
    val v_y1 g z=Program.y1 (chart cs rr g z) := by
  have e:=reflect_eq _ _ _ g z p.base ck_y1
  exact e.symm.trans (moment_val cs rr g z p .y1)

def r_gap : Form:=(minus v_h v_j)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ck_gap : check (poly cs) 224 1 r_gap v_gap=true:=by decide
theorem h_gap {K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :
    val v_gap g z=Program.gap (chart cs rr g z) := by
  have e:=reflect_eq _ _ _ g z p.base ck_gap
  simpa only [r_gap,Program.gap,plus_val,minus_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,pw_val _ _ 3 _ _ p.upper,pw_val _ _ 4 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_zero,Int.cast_one,h_h g z p,h_j g z p] using e.symm

def r_wa : Form:=(minus v_y1 (prod lawC v_j v_y0))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ck_wa : check (poly cs) 354 27 r_wa v_wa=true:=by decide
theorem h_wa {K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :
    val v_wa g z=Program.wa (chart cs rr g z) := by
  have e:=reflect_eq _ _ _ g z p.base ck_wa
  simpa only [r_wa,Program.wa,plus_val,minus_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,pw_val _ _ 3 _ _ p.upper,pw_val _ _ 4 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_zero,Int.cast_one,h_j g z p,h_y0 g z p,h_y1 g z p] using e.symm

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.D28F
