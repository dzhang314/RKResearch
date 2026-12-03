module

public import RKCert.ReviewedNative.SDIRK8FourQ28LPayPage001

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LPay
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_b0fit : Form:=(minus (prod lawC v_b0mass bq2) (together (prod lawC v_b0mass (minus (together (pw lawC D28R.v_g 2) (prod lawC (prod lawC (castP [2]) D28R.v_g) D28R.v_h)) (pw lawC D28R.v_h 2))) (prod lawC (prod lawC (castP [2]) (prod lawC (prod lawC D28R.v_h (minus (together (minus (pw lawC D28R.v_h 2) (prod lawC (prod lawC (castP [2]) D28R.v_g) D28R.v_h)) D28R.v_root) (pw lawC D28R.v_g 2))) (minus D28R.v_h D28R.v_j))) (minus D28R.v_y1 (prod lawC D28R.v_j D28R.v_y0)))))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_b0fit : check (poly cs) 1746 135 r_b0fit (castP [0])=true:=by decide
def s_b0fit (g z : K) : K:=(((s_b0mass g z)*(val bq2 g z))-(((s_b0mass g z)*((((Program.g (chart cs true g z))^2)+((2*(Program.g (chart cs true g z)))*(Program.h (chart cs true g z))))-((Program.h (chart cs true g z))^2)))+((2*(((Program.h (chart cs true g z))*(((((Program.h (chart cs true g z))^2)-((2*(Program.g (chart cs true g z)))*(Program.h (chart cs true g z))))+(val D28R.v_root g z))-((Program.g (chart cs true g z))^2)))*((Program.h (chart cs true g z))-(Program.j (chart cs true g z)))))*((Program.y1 (chart cs true g z))-((Program.j (chart cs true g z))*(Program.y0 (chart cs true g z)))))))
theorem h_b0fit (g z : K) (p : Point cs g z) : val (castP [0]) g z=s_b0fit g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_b0fit).symm
  simpa only [s_b0fit,r_b0fit,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_b0mass g z p,D28R.h_g g z p,int_val,D28R.h_h g z p,D28R.h_j g z p,D28R.h_y1 g z p,D28R.h_y0 g z p] using v

def r_b1mass : Form:=(prod lawC (minus D28R.v_j D28R.v_h) (minus (together (minus D28R.v_m4 (prod lawC (together (prod lawC (castP [2]) D28R.v_g) D28R.v_h) D28R.v_m3)) (prod lawC (minus (together (prod lawC (prod lawC (castP [2]) D28R.v_g) D28R.v_h) D28R.v_root) (pw lawC D28R.v_g 2)) D28R.v_m2)) (prod lawC (prod lawC (minus D28R.v_root (pw lawC D28R.v_g 2)) D28R.v_h) D28R.v_m1)))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_b1mass : check (poly cs) 1519 81 r_b1mass v_b1mass=true:=by decide
def s_b1mass (g z : K) : K:=(((Program.j (chart cs true g z))-(Program.h (chart cs true g z)))*((((Program.m4 (chart cs true g z))-(((2*(Program.g (chart cs true g z)))+(Program.h (chart cs true g z)))*(Program.m3 (chart cs true g z))))+(((((2*(Program.g (chart cs true g z)))*(Program.h (chart cs true g z)))+(val D28R.v_root g z))-((Program.g (chart cs true g z))^2))*(Program.m2 (chart cs true g z))))-((((val D28R.v_root g z)-((Program.g (chart cs true g z))^2))*(Program.h (chart cs true g z)))*(Program.m1 (chart cs true g z)))))
theorem h_b1mass (g z : K) (p : Point cs g z) : val v_b1mass g z=s_b1mass g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_b1mass).symm
  simpa only [s_b1mass,r_b1mass,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,D28R.h_j g z p,D28R.h_h g z p,D28R.h_m4 g z p,int_val,D28R.h_g g z p,D28R.h_m3 g z p,D28R.h_m2 g z p,D28R.h_m1 g z p] using v

def r_b1unit : Form:=(prod lawC v_b1mass binv1)
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_b1unit : check (poly cs) 999 27 r_b1unit (castP [1])=true:=by decide
def s_b1unit (g z : K) : K:=((s_b1mass g z)*(val binv1 g z))
theorem h_b1unit (g z : K) (p : Point cs g z) : val (castP [1]) g z=s_b1unit g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_b1unit).symm
  simpa only [s_b1unit,r_b1unit,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_b1mass g z p] using v

def r_b1fit : Form:=(minus (prod lawC v_b1mass bq3) (together (prod lawC v_b1mass (minus (together (pw lawC D28R.v_g 2) (prod lawC (prod lawC (castP [2]) D28R.v_g) D28R.v_j)) (pw lawC D28R.v_j 2))) (prod lawC (prod lawC (castP [2]) (prod lawC (prod lawC D28R.v_j (minus (together (minus (pw lawC D28R.v_j 2) (prod lawC (prod lawC (castP [2]) D28R.v_g) D28R.v_j)) D28R.v_root) (pw lawC D28R.v_g 2))) (minus D28R.v_j D28R.v_h))) (minus D28R.v_y1 (prod lawC D28R.v_h D28R.v_y0)))))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_b1fit : check (poly cs) 1655 135 r_b1fit (castP [0])=true:=by decide
def s_b1fit (g z : K) : K:=(((s_b1mass g z)*(val bq3 g z))-(((s_b1mass g z)*((((Program.g (chart cs true g z))^2)+((2*(Program.g (chart cs true g z)))*(Program.j (chart cs true g z))))-((Program.j (chart cs true g z))^2)))+((2*(((Program.j (chart cs true g z))*(((((Program.j (chart cs true g z))^2)-((2*(Program.g (chart cs true g z)))*(Program.j (chart cs true g z))))+(val D28R.v_root g z))-((Program.g (chart cs true g z))^2)))*((Program.j (chart cs true g z))-(Program.h (chart cs true g z)))))*((Program.y1 (chart cs true g z))-((Program.h (chart cs true g z))*(Program.y0 (chart cs true g z)))))))
theorem h_b1fit (g z : K) (p : Point cs g z) : val (castP [0]) g z=s_b1fit g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_b1fit).symm
  simpa only [s_b1fit,r_b1fit,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_b1mass g z p,D28R.h_g g z p,int_val,D28R.h_j g z p,D28R.h_h g z p,D28R.h_y1 g z p,D28R.h_y0 g z p] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LPay
