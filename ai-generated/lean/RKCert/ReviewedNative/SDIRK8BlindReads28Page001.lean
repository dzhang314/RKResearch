module

public import RKCert.ReviewedNative.SDIRK8BlindReads28Page000

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_M20 : Form:=(prod lawC (together (together (castP [8]) (prod lawC (X cs) (together (castP [-25]) (prod lawC (X cs) (castP [20]))))) (prod lawC G (together (together (castP [-15]) (prod lawC (X cs) (together (castP [60]) (prod lawC (X cs) (castP [-60]))))) (prod lawC G (together (together (castP [0]) (prod lawC (X cs) (together (castP [-30]) (prod lawC (X cs) (castP [60]))))) (prod lawC G (together (castP [10]) (prod lawC (X cs) (castP [-20]))))))))) (atom 39 [1] []))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_M20 : check (poly cs) 336 29 r_M20 v_M20=true:=by decide
def s_M20 (g z : K) : K:=(BlindProducts.Models.fM20 g (val (X cs) g z))
theorem h_M20 (g z : K) (p : Point cs g z) : val v_M20 g z=((BlindProducts.Models.fM20 g (val (X cs) g z))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_M20).symm
  have e : val v_M20 g z=(((8+((val (X cs) g z)*(-25+((val (X cs) g z)*20))))+(g*((-15+((val (X cs) g z)*(60+((val (X cs) g z)*-60))))+(g*((0+((val (X cs) g z)*(-30+((val (X cs) g z)*60))))+(g*(10+((val (X cs) g z)*-20))))))))*(1/40)) := by
    simpa only [r_M20,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,exact_frac 39 g z,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_M01 : Form:=(prod lawC (together (together (castP [-1]) (prod lawC (X cs) (together (castP [5]) (prod lawC (X cs) (castP [-9]))))) (prod lawC G (together (together (castP [3]) (prod lawC (X cs) (together (castP [-12]) (prod lawC (X cs) (castP [18]))))) (prod lawC G (together (castP [3]) (prod lawC (X cs) (castP [-6]))))))) (atom 11 [1] []))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_M01 : check (poly cs) 331 28 r_M01 v_M01=true:=by decide
def s_M01 (g z : K) : K:=(BlindProducts.Models.fM01 g (val (X cs) g z))
theorem h_M01 (g z : K) (p : Point cs g z) : val v_M01 g z=((BlindProducts.Models.fM01 g (val (X cs) g z))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_M01).symm
  have e : val v_M01 g z=(((-1+((val (X cs) g z)*(5+((val (X cs) g z)*-9))))+(g*((3+((val (X cs) g z)*(-12+((val (X cs) g z)*18))))+(g*(3+((val (X cs) g z)*-6))))))*(1/12)) := by
    simpa only [r_M01,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,exact_frac 11 g z,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
