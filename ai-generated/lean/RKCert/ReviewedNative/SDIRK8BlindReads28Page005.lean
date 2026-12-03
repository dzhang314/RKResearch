module

public import RKCert.ReviewedNative.SDIRK8BlindReads28Page004

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_M13 : Form:=(prod lawC (together (together (castP [-6]) (prod lawC (X cs) (together (castP [35]) (prod lawC (X cs) (castP [-63]))))) (prod lawC G (together (together (castP [49]) (prod lawC (X cs) (together (castP [-294]) (prod lawC (X cs) (castP [630]))))) (prod lawC G (together (together (castP [-147]) (prod lawC (X cs) (together (castP [840]) (prod lawC (X cs) (castP [-1890]))))) (prod lawC G (together (together (castP [210]) (prod lawC (X cs) (together (castP [-1120]) (prod lawC (X cs) (castP [2520]))))) (prod lawC G (together (together (castP [70]) (prod lawC (X cs) (together (castP [210]) (prod lawC (X cs) (castP [-1260]))))) (prod lawC G (together (castP [-210]) (prod lawC (X cs) (castP [420]))))))))))))) (atom 839 [1] []))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_M13 : check (poly cs) 349 31 r_M13 v_M13=true:=by decide
def s_M13 (g z : K) : K:=(BlindProducts.Models.fM13 g (val (X cs) g z))
theorem h_M13 (g z : K) (p : Point cs g z) : val v_M13 g z=((BlindProducts.Models.fM13 g (val (X cs) g z))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_M13).symm
  have e : val v_M13 g z=(((-6+((val (X cs) g z)*(35+((val (X cs) g z)*-63))))+(g*((49+((val (X cs) g z)*(-294+((val (X cs) g z)*630))))+(g*((-147+((val (X cs) g z)*(840+((val (X cs) g z)*-1890))))+(g*((210+((val (X cs) g z)*(-1120+((val (X cs) g z)*2520))))+(g*((70+((val (X cs) g z)*(210+((val (X cs) g z)*-1260))))+(g*(-210+((val (X cs) g z)*420))))))))))))*(1/840)) := by
    simpa only [r_M13,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,exact_frac 839 g z,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_M23 : Form:=(prod lawC (together (together (castP [-1]) (prod lawC (X cs) (together (castP [5]) (prod lawC (X cs) (castP [-7]))))) (prod lawC G (together (together (castP [11]) (prod lawC (X cs) (together (castP [-56]) (prod lawC (X cs) (castP [84]))))) (prod lawC G (together (together (castP [-49]) (prod lawC (X cs) (together (castP [252]) (prod lawC (X cs) (castP [-420]))))) (prod lawC G (together (together (castP [112]) (prod lawC (X cs) (together (castP [-560]) (prod lawC (X cs) (castP [980]))))) (prod lawC G (together (together (castP [-70]) (prod lawC (X cs) (together (castP [490]) (prod lawC (X cs) (castP [-1050]))))) (prod lawC G (together (together (castP [-70]) (prod lawC (X cs) (together (castP [0]) (prod lawC (X cs) (castP [420]))))) (prod lawC G (together (castP [70]) (prod lawC (X cs) (castP [-140]))))))))))))))) (atom 279 [1] []))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_M23 : check (poly cs) 348 32 r_M23 v_M23=true:=by decide
def s_M23 (g z : K) : K:=(BlindProducts.Models.fM23 g (val (X cs) g z))
theorem h_M23 (g z : K) (p : Point cs g z) : val v_M23 g z=((BlindProducts.Models.fM23 g (val (X cs) g z))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_M23).symm
  have e : val v_M23 g z=(((-1+((val (X cs) g z)*(5+((val (X cs) g z)*-7))))+(g*((11+((val (X cs) g z)*(-56+((val (X cs) g z)*84))))+(g*((-49+((val (X cs) g z)*(252+((val (X cs) g z)*-420))))+(g*((112+((val (X cs) g z)*(-560+((val (X cs) g z)*980))))+(g*((-70+((val (X cs) g z)*(490+((val (X cs) g z)*-1050))))+(g*((-70+((val (X cs) g z)*(0+((val (X cs) g z)*420))))+(g*(70+((val (X cs) g z)*-140))))))))))))))*(1/280)) := by
    simpa only [r_M23,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,exact_frac 279 g z,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
