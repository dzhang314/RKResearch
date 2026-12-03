module

public import RKCert.ReviewedNative.SDIRK8BlindReads28Page006

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_M24 : Form:=(prod lawC (together (together (castP [8]) (prod lawC (X cs) (together (castP [-45]) (prod lawC (X cs) (castP [72]))))) (prod lawC G (together (together (castP [-99]) (prod lawC (X cs) (together (castP [576]) (prod lawC (X cs) (castP [-1008]))))) (prod lawC G (together (together (castP [504]) (prod lawC (X cs) (together (castP [-3024]) (prod lawC (X cs) (castP [6048]))))) (prod lawC G (together (together (castP [-1344]) (prod lawC (X cs) (together (castP [8064]) (prod lawC (X cs) (castP [-17640]))))) (prod lawC G (together (together (castP [2016]) (prod lawC (X cs) (together (castP [-11970]) (prod lawC (X cs) (castP [27720]))))) (prod lawC G (together (together (castP [-630]) (prod lawC (X cs) (together (castP [7560]) (prod lawC (X cs) (castP [-22680]))))) (prod lawC G (together (together (castP [-1680]) (prod lawC (X cs) (together (castP [1260]) (prod lawC (X cs) (castP [7560]))))) (prod lawC G (together (castP [1260]) (prod lawC (X cs) (castP [-2520]))))))))))))))))) (atom 5039 [1] []))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_M24 : check (poly cs) 355 33 r_M24 v_M24=true:=by decide
def s_M24 (g z : K) : K:=(BlindProducts.Models.fM24 g (val (X cs) g z))
theorem h_M24 (g z : K) (p : Point cs g z) : val v_M24 g z=((BlindProducts.Models.fM24 g (val (X cs) g z))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_M24).symm
  have e : val v_M24 g z=(((8+((val (X cs) g z)*(-45+((val (X cs) g z)*72))))+(g*((-99+((val (X cs) g z)*(576+((val (X cs) g z)*-1008))))+(g*((504+((val (X cs) g z)*(-3024+((val (X cs) g z)*6048))))+(g*((-1344+((val (X cs) g z)*(8064+((val (X cs) g z)*-17640))))+(g*((2016+((val (X cs) g z)*(-11970+((val (X cs) g z)*27720))))+(g*((-630+((val (X cs) g z)*(7560+((val (X cs) g z)*-22680))))+(g*((-1680+((val (X cs) g z)*(1260+((val (X cs) g z)*7560))))+(g*(1260+((val (X cs) g z)*-2520))))))))))))))))*(1/5040)) := by
    simpa only [r_M24,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,exact_frac 5039 g z,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_Q000 : Form:=(prod lawC (together (together (castP [15]) (prod lawC (X cs) (together (castP [-35]) (prod lawC (X cs) (castP [21]))))) (prod lawC G (together (together (castP [-140]) (prod lawC (X cs) (together (castP [336]) (prod lawC (X cs) (castP [-210]))))) (prod lawC G (together (together (castP [420]) (prod lawC (X cs) (together (castP [-1050]) (prod lawC (X cs) (castP [700]))))) (prod lawC G (together (together (castP [-420]) (prod lawC (X cs) (together (castP [1120]) (prod lawC (X cs) (castP [-840]))))) (prod lawC G (together (castP [140]) (prod lawC (X cs) (together (castP [-420]) (prod lawC (X cs) (castP [420]))))))))))))) (atom 419 [1] []))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_Q000 : check (poly cs) 343 31 r_Q000 v_Q000=true:=by decide
def s_Q000 (g z : K) : K:=(BlindProducts.Models.fQ000 g (val (X cs) g z))
theorem h_Q000 (g z : K) (p : Point cs g z) : val v_Q000 g z=((BlindProducts.Models.fQ000 g (val (X cs) g z))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_Q000).symm
  have e : val v_Q000 g z=(((15+((val (X cs) g z)*(-35+((val (X cs) g z)*21))))+(g*((-140+((val (X cs) g z)*(336+((val (X cs) g z)*-210))))+(g*((420+((val (X cs) g z)*(-1050+((val (X cs) g z)*700))))+(g*((-420+((val (X cs) g z)*(1120+((val (X cs) g z)*-840))))+(g*(140+((val (X cs) g z)*(-420+((val (X cs) g z)*420))))))))))))*(1/420)) := by
    simpa only [r_Q000,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,exact_frac 419 g z,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
