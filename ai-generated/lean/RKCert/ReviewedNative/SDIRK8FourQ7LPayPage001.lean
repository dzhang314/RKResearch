module

public import RKCert.ReviewedNative.SDIRK8FourQ7LPayPage000

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ7LPay
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_f1unit : Form:=(prod lawC v_f1mass finv1)
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_f1unit : check (poly cs) 600 12 r_f1unit (castP [1])=true:=by decide
def s_f1unit (g z : K) : K:=((s_f1mass g z)*(val finv1 g z))
theorem h_f1unit (g z : K) (p : Point cs g z) : val (castP [1]) g z=s_f1unit g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_f1unit).symm
  simpa only [s_f1unit,r_f1unit,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_f1mass g z p] using v

def r_f1fit : Form:=(minus (prod lawC v_f1mass fq3) (together (prod lawC v_f1mass (minus (together (pw lawC D7F.v_g 2) (prod lawC (prod lawC (castP [2]) D7F.v_g) D7F.v_j)) (pw lawC D7F.v_j 2))) (prod lawC (prod lawC (castP [2]) (prod lawC (prod lawC D7F.v_j (minus (together (minus (pw lawC D7F.v_j 2) (prod lawC (prod lawC (castP [2]) D7F.v_g) D7F.v_j)) D7F.v_root) (pw lawC D7F.v_g 2))) (minus D7F.v_j D7F.v_h))) (minus D7F.v_y1 (prod lawC D7F.v_h D7F.v_y0)))))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_f1fit : check (poly cs) 841 30 r_f1fit (castP [0])=true:=by decide
def s_f1fit (g z : K) : K:=(((s_f1mass g z)*(val fq3 g z))-(((s_f1mass g z)*((((Program.g (chart cs false g z))^2)+((2*(Program.g (chart cs false g z)))*(Program.j (chart cs false g z))))-((Program.j (chart cs false g z))^2)))+((2*(((Program.j (chart cs false g z))*(((((Program.j (chart cs false g z))^2)-((2*(Program.g (chart cs false g z)))*(Program.j (chart cs false g z))))+(val D7F.v_root g z))-((Program.g (chart cs false g z))^2)))*((Program.j (chart cs false g z))-(Program.h (chart cs false g z)))))*((Program.y1 (chart cs false g z))-((Program.h (chart cs false g z))*(Program.y0 (chart cs false g z)))))))
theorem h_f1fit (g z : K) (p : Point cs g z) : val (castP [0]) g z=s_f1fit g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_f1fit).symm
  simpa only [s_f1fit,r_f1fit,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_f1mass g z p,D7F.h_g g z p,int_val,D7F.h_j g z p,D7F.h_h g z p,D7F.h_y1 g z p,D7F.h_y0 g z p] using v

def r_b0mass : Form:=(prod lawC (minus D7R.v_h D7R.v_j) (minus (together (minus D7R.v_m4 (prod lawC (together (prod lawC (castP [2]) D7R.v_g) D7R.v_j) D7R.v_m3)) (prod lawC (minus (together (prod lawC (prod lawC (castP [2]) D7R.v_g) D7R.v_j) D7R.v_root) (pw lawC D7R.v_g 2)) D7R.v_m2)) (prod lawC (prod lawC (minus D7R.v_root (pw lawC D7R.v_g 2)) D7R.v_j) D7R.v_m1)))
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_b0mass : check (poly cs) 920 18 r_b0mass v_b0mass=true:=by decide
def s_b0mass (g z : K) : K:=(((Program.h (chart cs true g z))-(Program.j (chart cs true g z)))*((((Program.m4 (chart cs true g z))-(((2*(Program.g (chart cs true g z)))+(Program.j (chart cs true g z)))*(Program.m3 (chart cs true g z))))+(((((2*(Program.g (chart cs true g z)))*(Program.j (chart cs true g z)))+(val D7R.v_root g z))-((Program.g (chart cs true g z))^2))*(Program.m2 (chart cs true g z))))-((((val D7R.v_root g z)-((Program.g (chart cs true g z))^2))*(Program.j (chart cs true g z)))*(Program.m1 (chart cs true g z)))))
theorem h_b0mass (g z : K) (p : Point cs g z) : val v_b0mass g z=s_b0mass g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_b0mass).symm
  simpa only [s_b0mass,r_b0mass,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,D7R.h_h g z p,D7R.h_j g z p,D7R.h_m4 g z p,int_val,D7R.h_g g z p,D7R.h_m3 g z p,D7R.h_m2 g z p,D7R.h_m1 g z p] using v

def r_b0unit : Form:=(prod lawC v_b0mass binv0)
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_b0unit : check (poly cs) 624 12 r_b0unit (castP [1])=true:=by decide
def s_b0unit (g z : K) : K:=((s_b0mass g z)*(val binv0 g z))
theorem h_b0unit (g z : K) (p : Point cs g z) : val (castP [1]) g z=s_b0unit g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_b0unit).symm
  simpa only [s_b0unit,r_b0unit,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_b0mass g z p] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ7LPay
