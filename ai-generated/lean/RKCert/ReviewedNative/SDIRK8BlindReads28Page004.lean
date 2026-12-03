module

public import RKCert.ReviewedNative.SDIRK8BlindReads28Page003

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_M22 : Form:=(prod lawC (together (together (castP [8]) (prod lawC (X cs) (together (castP [-35]) (prod lawC (X cs) (castP [42]))))) (prod lawC G (together (together (castP [-77]) (prod lawC (X cs) (together (castP [336]) (prod lawC (X cs) (castP [-420]))))) (prod lawC G (together (together (castP [294]) (prod lawC (X cs) (together (castP [-1260]) (prod lawC (X cs) (castP [1680]))))) (prod lawC G (together (together (castP [-280]) (prod lawC (X cs) (together (castP [1540]) (prod lawC (X cs) (castP [-2520]))))) (prod lawC G (together (together (castP [-140]) (prod lawC (X cs) (together (castP [-210]) (prod lawC (X cs) (castP [1260]))))) (prod lawC G (together (castP [210]) (prod lawC (X cs) (castP [-420]))))))))))))) (atom 839 [1] []))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_M22 : check (poly cs) 349 31 r_M22 v_M22=true:=by decide
def s_M22 (g z : K) : K:=(BlindProducts.Models.fM22 g (val (X cs) g z))
theorem h_M22 (g z : K) (p : Point cs g z) : val v_M22 g z=((BlindProducts.Models.fM22 g (val (X cs) g z))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_M22).symm
  have e : val v_M22 g z=(((8+((val (X cs) g z)*(-35+((val (X cs) g z)*42))))+(g*((-77+((val (X cs) g z)*(336+((val (X cs) g z)*-420))))+(g*((294+((val (X cs) g z)*(-1260+((val (X cs) g z)*1680))))+(g*((-280+((val (X cs) g z)*(1540+((val (X cs) g z)*-2520))))+(g*((-140+((val (X cs) g z)*(-210+((val (X cs) g z)*1260))))+(g*(210+((val (X cs) g z)*-420))))))))))))*(1/840)) := by
    simpa only [r_M22,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,exact_frac 839 g z,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_M03 : Form:=(prod lawC (together (together (castP [-2]) (prod lawC (X cs) (together (castP [15]) (prod lawC (X cs) (castP [-45]))))) (prod lawC G (together (together (castP [9]) (prod lawC (X cs) (together (castP [-60]) (prod lawC (X cs) (castP [180]))))) (prod lawC G (together (together (castP [-15]) (prod lawC (X cs) (together (castP [90]) (prod lawC (X cs) (castP [-270]))))) (prod lawC G (together (together (castP [10]) (prod lawC (X cs) (together (castP [-60]) (prod lawC (X cs) (castP [180]))))) (prod lawC G (together (castP [30]) (prod lawC (X cs) (castP [-60]))))))))))) (atom 119 [1] []))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_M03 : check (poly cs) 334 30 r_M03 v_M03=true:=by decide
def s_M03 (g z : K) : K:=(BlindProducts.Models.fM03 g (val (X cs) g z))
theorem h_M03 (g z : K) (p : Point cs g z) : val v_M03 g z=((BlindProducts.Models.fM03 g (val (X cs) g z))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_M03).symm
  have e : val v_M03 g z=(((-2+((val (X cs) g z)*(15+((val (X cs) g z)*-45))))+(g*((9+((val (X cs) g z)*(-60+((val (X cs) g z)*180))))+(g*((-15+((val (X cs) g z)*(90+((val (X cs) g z)*-270))))+(g*((10+((val (X cs) g z)*(-60+((val (X cs) g z)*180))))+(g*(30+((val (X cs) g z)*-60))))))))))*(1/120)) := by
    simpa only [r_M03,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,exact_frac 119 g z,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
