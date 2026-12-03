module

public import RKCert.ReviewedNative.SDIRK8BlindReads28Data

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_M00 : Form:=(prod lawC (together (together (castP [4]) (prod lawC (X cs) (together (castP [-15]) (prod lawC (X cs) (castP [18]))))) (prod lawC G (together (castP [3]) (prod lawC (X cs) (castP [-6]))))) (atom 11 [1] []))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_M00 : check (poly cs) 329 27 r_M00 v_M00=true:=by decide
def s_M00 (g z : K) : K:=(BlindProducts.Models.fM00 g (val (X cs) g z))
theorem h_M00 (g z : K) (p : Point cs g z) : val v_M00 g z=((BlindProducts.Models.fM00 g (val (X cs) g z))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_M00).symm
  have e : val v_M00 g z=(((4+((val (X cs) g z)*(-15+((val (X cs) g z)*18))))+(g*(3+((val (X cs) g z)*-6))))*(1/12)) := by
    simpa only [r_M00,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,exact_frac 11 g z,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_M10 : Form:=(prod lawC (together (together (castP [3]) (prod lawC (X cs) (together (castP [-10]) (prod lawC (X cs) (castP [9]))))) (prod lawC G (together (together (castP [-2]) (prod lawC (X cs) (together (castP [12]) (prod lawC (X cs) (castP [-18]))))) (prod lawC G (together (castP [-3]) (prod lawC (X cs) (castP [6]))))))) (atom 11 [1] []))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_M10 : check (poly cs) 330 28 r_M10 v_M10=true:=by decide
def s_M10 (g z : K) : K:=(BlindProducts.Models.fM10 g (val (X cs) g z))
theorem h_M10 (g z : K) (p : Point cs g z) : val v_M10 g z=((BlindProducts.Models.fM10 g (val (X cs) g z))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_M10).symm
  have e : val v_M10 g z=(((3+((val (X cs) g z)*(-10+((val (X cs) g z)*9))))+(g*((-2+((val (X cs) g z)*(12+((val (X cs) g z)*-18))))+(g*(-3+((val (X cs) g z)*6))))))*(1/12)) := by
    simpa only [r_M10,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,exact_frac 11 g z,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
