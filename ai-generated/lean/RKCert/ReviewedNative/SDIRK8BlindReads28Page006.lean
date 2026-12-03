module

public import RKCert.ReviewedNative.SDIRK8BlindReads28Page005

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_M04 : Form:=(prod lawC (together (together (castP [4]) (prod lawC (X cs) (together (castP [-35]) (prod lawC (X cs) (castP [126]))))) (prod lawC G (together (together (castP [-21]) (prod lawC (X cs) (together (castP [168]) (prod lawC (X cs) (castP [-630]))))) (prod lawC G (together (together (castP [42]) (prod lawC (X cs) (together (castP [-315]) (prod lawC (X cs) (castP [1260]))))) (prod lawC G (together (together (castP [-35]) (prod lawC (X cs) (together (castP [280]) (prod lawC (X cs) (castP [-1260]))))) (prod lawC G (together (together (castP [0]) (prod lawC (X cs) (together (castP [-105]) (prod lawC (X cs) (castP [630]))))) (prod lawC G (together (castP [105]) (prod lawC (X cs) (castP [-210]))))))))))))) (atom 419 [1] []))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_M04 : check (poly cs) 348 31 r_M04 v_M04=true:=by decide
def s_M04 (g z : K) : K:=(BlindProducts.Models.fM04 g (val (X cs) g z))
theorem h_M04 (g z : K) (p : Point cs g z) : val v_M04 g z=((BlindProducts.Models.fM04 g (val (X cs) g z))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_M04).symm
  have e : val v_M04 g z=(((4+((val (X cs) g z)*(-35+((val (X cs) g z)*126))))+(g*((-21+((val (X cs) g z)*(168+((val (X cs) g z)*-630))))+(g*((42+((val (X cs) g z)*(-315+((val (X cs) g z)*1260))))+(g*((-35+((val (X cs) g z)*(280+((val (X cs) g z)*-1260))))+(g*((0+((val (X cs) g z)*(-105+((val (X cs) g z)*630))))+(g*(105+((val (X cs) g z)*-210))))))))))))*(1/420)) := by
    simpa only [r_M04,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,exact_frac 419 g z,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_M14 : Form:=(prod lawC (together (together (castP [3]) (prod lawC (X cs) (together (castP [-20]) (prod lawC (X cs) (castP [42]))))) (prod lawC G (together (together (castP [-28]) (prod lawC (X cs) (together (castP [196]) (prod lawC (X cs) (castP [-504]))))) (prod lawC G (together (together (castP [98]) (prod lawC (X cs) (together (castP [-672]) (prod lawC (X cs) (castP [1890]))))) (prod lawC G (together (together (castP [-168]) (prod lawC (X cs) (together (castP [1120]) (prod lawC (X cs) (castP [-3360]))))) (prod lawC G (together (together (castP [140]) (prod lawC (X cs) (together (castP [-980]) (prod lawC (X cs) (castP [3150]))))) (prod lawC G (together (together (castP [140]) (prod lawC (X cs) (together (castP [0]) (prod lawC (X cs) (castP [-1260]))))) (prod lawC G (together (castP [-210]) (prod lawC (X cs) (castP [420]))))))))))))))) (atom 839 [1] []))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_M14 : check (poly cs) 348 32 r_M14 v_M14=true:=by decide
def s_M14 (g z : K) : K:=(BlindProducts.Models.fM14 g (val (X cs) g z))
theorem h_M14 (g z : K) (p : Point cs g z) : val v_M14 g z=((BlindProducts.Models.fM14 g (val (X cs) g z))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_M14).symm
  have e : val v_M14 g z=(((3+((val (X cs) g z)*(-20+((val (X cs) g z)*42))))+(g*((-28+((val (X cs) g z)*(196+((val (X cs) g z)*-504))))+(g*((98+((val (X cs) g z)*(-672+((val (X cs) g z)*1890))))+(g*((-168+((val (X cs) g z)*(1120+((val (X cs) g z)*-3360))))+(g*((140+((val (X cs) g z)*(-980+((val (X cs) g z)*3150))))+(g*((140+((val (X cs) g z)*(0+((val (X cs) g z)*-1260))))+(g*(-210+((val (X cs) g z)*420))))))))))))))*(1/840)) := by
    simpa only [r_M14,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,exact_frac 839 g z,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
