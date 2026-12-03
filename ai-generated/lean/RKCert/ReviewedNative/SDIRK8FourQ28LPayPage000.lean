module

public import RKCert.ReviewedNative.SDIRK8FourQ28LPayData

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LPay
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_f0mass : Form:=(prod lawC (minus D28F.v_h D28F.v_j) (minus (together (minus D28F.v_m4 (prod lawC (together (prod lawC (castP [2]) D28F.v_g) D28F.v_j) D28F.v_m3)) (prod lawC (minus (together (prod lawC (prod lawC (castP [2]) D28F.v_g) D28F.v_j) D28F.v_root) (pw lawC D28F.v_g 2)) D28F.v_m2)) (prod lawC (prod lawC (minus D28F.v_root (pw lawC D28F.v_g 2)) D28F.v_j) D28F.v_m1)))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_f0mass : check (poly cs) 1518 81 r_f0mass v_f0mass=true:=by decide
def s_f0mass (g z : K) : K:=(((Program.h (chart cs false g z))-(Program.j (chart cs false g z)))*((((Program.m4 (chart cs false g z))-(((2*(Program.g (chart cs false g z)))+(Program.j (chart cs false g z)))*(Program.m3 (chart cs false g z))))+(((((2*(Program.g (chart cs false g z)))*(Program.j (chart cs false g z)))+(val D28F.v_root g z))-((Program.g (chart cs false g z))^2))*(Program.m2 (chart cs false g z))))-((((val D28F.v_root g z)-((Program.g (chart cs false g z))^2))*(Program.j (chart cs false g z)))*(Program.m1 (chart cs false g z)))))
theorem h_f0mass (g z : K) (p : Point cs g z) : val v_f0mass g z=s_f0mass g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_f0mass).symm
  simpa only [s_f0mass,r_f0mass,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,D28F.h_h g z p,D28F.h_j g z p,D28F.h_m4 g z p,int_val,D28F.h_g g z p,D28F.h_m3 g z p,D28F.h_m2 g z p,D28F.h_m1 g z p] using v

def r_f0unit : Form:=(prod lawC v_f0mass finv0)
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_f0unit : check (poly cs) 1037 27 r_f0unit (castP [1])=true:=by decide
def s_f0unit (g z : K) : K:=((s_f0mass g z)*(val finv0 g z))
theorem h_f0unit (g z : K) (p : Point cs g z) : val (castP [1]) g z=s_f0unit g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_f0unit).symm
  simpa only [s_f0unit,r_f0unit,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_f0mass g z p] using v

def r_f0fit : Form:=(minus (prod lawC v_f0mass fq2) (together (prod lawC v_f0mass (minus (together (pw lawC D28F.v_g 2) (prod lawC (prod lawC (castP [2]) D28F.v_g) D28F.v_h)) (pw lawC D28F.v_h 2))) (prod lawC (prod lawC (castP [2]) (prod lawC (prod lawC D28F.v_h (minus (together (minus (pw lawC D28F.v_h 2) (prod lawC (prod lawC (castP [2]) D28F.v_g) D28F.v_h)) D28F.v_root) (pw lawC D28F.v_g 2))) (minus D28F.v_h D28F.v_j))) (minus D28F.v_y1 (prod lawC D28F.v_j D28F.v_y0)))))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_f0fit : check (poly cs) 1746 135 r_f0fit (castP [0])=true:=by decide
def s_f0fit (g z : K) : K:=(((s_f0mass g z)*(val fq2 g z))-(((s_f0mass g z)*((((Program.g (chart cs false g z))^2)+((2*(Program.g (chart cs false g z)))*(Program.h (chart cs false g z))))-((Program.h (chart cs false g z))^2)))+((2*(((Program.h (chart cs false g z))*(((((Program.h (chart cs false g z))^2)-((2*(Program.g (chart cs false g z)))*(Program.h (chart cs false g z))))+(val D28F.v_root g z))-((Program.g (chart cs false g z))^2)))*((Program.h (chart cs false g z))-(Program.j (chart cs false g z)))))*((Program.y1 (chart cs false g z))-((Program.j (chart cs false g z))*(Program.y0 (chart cs false g z)))))))
theorem h_f0fit (g z : K) (p : Point cs g z) : val (castP [0]) g z=s_f0fit g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_f0fit).symm
  simpa only [s_f0fit,r_f0fit,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_f0mass g z p,D28F.h_g g z p,int_val,D28F.h_h g z p,D28F.h_j g z p,D28F.h_y1 g z p,D28F.h_y0 g z p] using v

def r_f1mass : Form:=(prod lawC (minus D28F.v_j D28F.v_h) (minus (together (minus D28F.v_m4 (prod lawC (together (prod lawC (castP [2]) D28F.v_g) D28F.v_h) D28F.v_m3)) (prod lawC (minus (together (prod lawC (prod lawC (castP [2]) D28F.v_g) D28F.v_h) D28F.v_root) (pw lawC D28F.v_g 2)) D28F.v_m2)) (prod lawC (prod lawC (minus D28F.v_root (pw lawC D28F.v_g 2)) D28F.v_h) D28F.v_m1)))
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_f1mass : check (poly cs) 1519 81 r_f1mass v_f1mass=true:=by decide
def s_f1mass (g z : K) : K:=(((Program.j (chart cs false g z))-(Program.h (chart cs false g z)))*((((Program.m4 (chart cs false g z))-(((2*(Program.g (chart cs false g z)))+(Program.h (chart cs false g z)))*(Program.m3 (chart cs false g z))))+(((((2*(Program.g (chart cs false g z)))*(Program.h (chart cs false g z)))+(val D28F.v_root g z))-((Program.g (chart cs false g z))^2))*(Program.m2 (chart cs false g z))))-((((val D28F.v_root g z)-((Program.g (chart cs false g z))^2))*(Program.h (chart cs false g z)))*(Program.m1 (chart cs false g z)))))
theorem h_f1mass (g z : K) (p : Point cs g z) : val v_f1mass g z=s_f1mass g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_f1mass).symm
  simpa only [s_f1mass,r_f1mass,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,D28F.h_j g z p,D28F.h_h g z p,D28F.h_m4 g z p,int_val,D28F.h_g g z p,D28F.h_m3 g z p,D28F.h_m2 g z p,D28F.h_m1 g z p] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LPay
