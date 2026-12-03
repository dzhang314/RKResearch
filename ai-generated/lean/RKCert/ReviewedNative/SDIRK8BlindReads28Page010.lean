module

public import RKCert.ReviewedNative.SDIRK8BlindReads28Page009

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_Q111 : Form:=(prod lawC (together (castP [-5]) (prod lawC G (together (castP [160]) (prod lawC G (together (castP [-1932]) (prod lawC G (together (castP [11256]) (prod lawC G (together (castP [-33600]) (prod lawC G (together (castP [50400]) (prod lawC G (together (castP [-35280]) (prod lawC G (castP [10080]))))))))))))))) (atom 10079 [1] []))
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_Q111 : check (poly cs) 33 1 r_Q111 v_Q111=true:=by decide
def s_Q111 (g z : K) : K:=(BlindProducts.Models.fQ111 g (val (X cs) g z))
theorem h_Q111 (g z : K) (p : Point cs g z) : val v_Q111 g z=((BlindProducts.Models.fQ111 g (val (X cs) g z))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_Q111).symm
  have e : val v_Q111 g z=((-5+(g*(160+(g*(-1932+(g*(11256+(g*(-33600+(g*(50400+(g*(-35280+(g*10080))))))))))))))*(1/10080)) := by
    simpa only [r_Q111,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,exact_frac 10079 g z,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_C0 : Form:=(together (castP [40320]) (prod lawC G (together (castP [-2257920]) (prod lawC G (together (castP [47416320]) (prod lawC G (together (castP [-474163200]) (prod lawC G (together (castP [2370816000]) (prod lawC G (together (castP [-5689958400]) (prod lawC G (together (castP [5689958400]) (prod lawC G (castP [-1625702400])))))))))))))))
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_C0 : check (poly cs) 36 1 r_C0 v_C0=true:=by decide
def s_C0 (g z : K) : K:=(BlindProducts.Models.fC0 g (val (X cs) g z))
theorem h_C0 (g z : K) (p : Point cs g z) : val v_C0 g z=((BlindProducts.Models.fC0 g (val (X cs) g z))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_C0).symm
  have e : val v_C0 g z=(40320+(g*(-2257920+(g*(47416320+(g*(-474163200+(g*(2370816000+(g*(-5689958400+(g*(5689958400+(g*-1625702400)))))))))))))) := by
    simpa only [r_C0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
