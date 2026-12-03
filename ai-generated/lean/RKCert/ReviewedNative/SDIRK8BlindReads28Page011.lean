module

public import RKCert.ReviewedNative.SDIRK8BlindReads28Page010

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_C1 : Form:=(together (together (castP [120960]) (prod lawC (X cs) (castP [-322560]))) (prod lawC G (together (together (castP [-5160960]) (prod lawC (X cs) (castP [13547520]))) (prod lawC G (together (together (castP [79027200]) (prod lawC (X cs) (castP [-203212800]))) (prod lawC G (together (together (castP [-541900800]) (prod lawC (X cs) (castP [1354752000]))) (prod lawC G (together (together (castP [1693440000]) (prod lawC (X cs) (castP [-4064256000]))) (prod lawC G (together (together (castP [-2167603200]) (prod lawC (X cs) (castP [4877107200]))) (prod lawC G (together (castP [812851200]) (prod lawC (X cs) (castP [-1625702400])))))))))))))))
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_C1 : check (poly cs) 207 6 r_C1 v_C1=true:=by decide
def s_C1 (g z : K) : K:=(BlindProducts.Models.fC1 g (val (X cs) g z))
theorem h_C1 (g z : K) (p : Point cs g z) : val v_C1 g z=((BlindProducts.Models.fC1 g (val (X cs) g z))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_C1).symm
  have e : val v_C1 g z=((120960+((val (X cs) g z)*-322560))+(g*((-5160960+((val (X cs) g z)*13547520))+(g*((79027200+((val (X cs) g z)*-203212800))+(g*((-541900800+((val (X cs) g z)*1354752000))+(g*((1693440000+((val (X cs) g z)*-4064256000))+(g*((-2167603200+((val (X cs) g z)*4877107200))+(g*(812851200+((val (X cs) g z)*-1625702400)))))))))))))) := by
    simpa only [r_C1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_inverseUnit : Form:=(prod lawC G ivg)
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_inverseUnit : check (poly cs) 83 1 r_inverseUnit (castP [1])=true:=by decide
def s_inverseUnit (g z : K) : K:=(g*(val ivg g z))
theorem h_inverseUnit (g z : K) (p : Point cs g z) : val (castP [1]) g z=s_inverseUnit g z := by
  have v:=(reflect_eq _ _ _ g z p.base c_inverseUnit).symm
  simpa only [s_inverseUnit,r_inverseUnit,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,g_val g z] using v

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
