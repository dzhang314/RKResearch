module

public import RKCert.ReviewedNative.SDIRK8BlindReads28Page007

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_Q010 : Form:=(prod lawC (together (together (castP [30]) (prod lawC (X cs) (castP [-35]))) (prod lawC G (together (together (castP [-455]) (prod lawC (X cs) (castP [546]))) (prod lawC G (together (together (castP [2352]) (prod lawC (X cs) (castP [-2940]))) (prod lawC G (together (together (castP [-5040]) (prod lawC (X cs) (castP [6720]))) (prod lawC G (together (together (castP [4200]) (prod lawC (X cs) (castP [-6300]))) (prod lawC G (together (castP [-1260]) (prod lawC (X cs) (castP [2520]))))))))))))) (atom 2519 [1] []))
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_Q010 : check (poly cs) 207 5 r_Q010 v_Q010=true:=by decide
def s_Q010 (g z : K) : K:=(BlindProducts.Models.fQ010 g (val (X cs) g z))
theorem h_Q010 (g z : K) (p : Point cs g z) : val v_Q010 g z=((BlindProducts.Models.fQ010 g (val (X cs) g z))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_Q010).symm
  have e : val v_Q010 g z=(((30+((val (X cs) g z)*-35))+(g*((-455+((val (X cs) g z)*546))+(g*((2352+((val (X cs) g z)*-2940))+(g*((-5040+((val (X cs) g z)*6720))+(g*((4200+((val (X cs) g z)*-6300))+(g*(-1260+((val (X cs) g z)*2520))))))))))))*(1/2520)) := by
    simpa only [r_Q010,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,exact_frac 2519 g z,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_Q110 : Form:=(prod lawC (together (castP [5]) (prod lawC G (together (castP [-105]) (prod lawC G (together (castP [819]) (prod lawC G (together (castP [-2940]) (prod lawC G (together (castP [5040]) (prod lawC G (together (castP [-3780]) (prod lawC G (castP [1260]))))))))))))) (atom 1259 [1] []))
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_Q110 : check (poly cs) 27 1 r_Q110 v_Q110=true:=by decide
def s_Q110 (g z : K) : K:=(BlindProducts.Models.fQ110 g (val (X cs) g z))
theorem h_Q110 (g z : K) (p : Point cs g z) : val v_Q110 g z=((BlindProducts.Models.fQ110 g (val (X cs) g z))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_Q110).symm
  have e : val v_Q110 g z=((5+(g*(-105+(g*(819+(g*(-2940+(g*(5040+(g*(-3780+(g*1260))))))))))))*(1/1260)) := by
    simpa only [r_Q110,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,exact_frac 1259 g z,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
