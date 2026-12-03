module

public import RKCert.ReviewedNative.SDIRK8BlindFile28Page000

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_distinct : Form:=(prod lawC (minus fixed2 fixed1) iu3)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_distinct : check (poly cs) 334 27 r_distinct (castP [1])=true:=by decide
def s_distinct (g z : K) : K:=(((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))-(BlindProducts.Xrear g (val (DonorChart.Y cs) g z)))*(val iu3 g z))
theorem h_distinct (g z : K) (p : Point cs g z) : val (castP [1]) g z=s_distinct g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_distinct).symm
  simpa only [s_distinct,r_distinct,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,h_zr g z p,h_xr g z p] using v

theorem e_distinct (g z : K) (p : Point cs g z) : (((BlindProducts.Zrear g (val (DonorChart.Y cs) g z))-(BlindProducts.Xrear g (val (DonorChart.Y cs) g z)))*(val iu3 g z))=1 :=
  (h_distinct g z p).symm.trans (one_atom g z)

def r_runit0 : Form:=(prod lawC rho0 iu4)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_runit0 : check (poly cs) 437 27 r_runit0 (castP [1])=true:=by decide
def s_runit0 (g z : K) : K:=((val rho0 g z)*(val iu4 g z))
theorem h_runit0 (g z : K) (p : Point cs g z) : val (castP [1]) g z=s_runit0 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_runit0).symm
  simpa only [s_runit0,r_runit0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero] using v

theorem e_runit0 (g z : K) (p : Point cs g z) : ((val rho0 g z)*(val iu4 g z))=1 :=
  (h_runit0 g z p).symm.trans (one_atom g z)

def r_runit1 : Form:=(prod lawC rho1 iu5)
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_runit1 : check (poly cs) 421 27 r_runit1 (castP [1])=true:=by decide
def s_runit1 (g z : K) : K:=((val rho1 g z)*(val iu5 g z))
theorem h_runit1 (g z : K) (p : Point cs g z) : val (castP [1]) g z=s_runit1 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_runit1).symm
  simpa only [s_runit1,r_runit1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero] using v

theorem e_runit1 (g z : K) (p : Point cs g z) : ((val rho1 g z)*(val iu5 g z))=1 :=
  (h_runit1 g z p).symm.trans (one_atom g z)

def r_charge0 : Form:=(together rho0 rho1)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_charge0 : check (poly cs) 197 1 r_charge0 BlindReads28.sample_y0=true:=by decide
def s_charge0 (g z : K) : K:=((val rho0 g z)+(val rho1 g z))
theorem h_charge0 (g z : K) (p : Point cs g z) : val BlindReads28.sample_y0 g z=s_charge0 g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_charge0).symm
  simpa only [s_charge0,r_charge0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
