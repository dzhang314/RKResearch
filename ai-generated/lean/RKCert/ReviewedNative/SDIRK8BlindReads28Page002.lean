module

public import RKCert.ReviewedNative.SDIRK8BlindReads28Page001

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_M11 : Form:=(prod lawC (together (together (castP [-6]) (prod lawC (X cs) (together (castP [25]) (prod lawC (X cs) (castP [-30]))))) (prod lawC G (together (together (castP [35]) (prod lawC (X cs) (together (castP [-140]) (prod lawC (X cs) (castP [180]))))) (prod lawC G (together (together (castP [-10]) (prod lawC (X cs) (together (castP [90]) (prod lawC (X cs) (castP [-180]))))) (prod lawC G (together (castP [-30]) (prod lawC (X cs) (castP [60]))))))))) (atom 119 [1] []))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_M11 : check (poly cs) 337 29 r_M11 v_M11=true:=by decide
def s_M11 (g z : K) : K:=(BlindProducts.Models.fM11 g (val (X cs) g z))
theorem h_M11 (g z : K) (p : Point cs g z) : val v_M11 g z=((BlindProducts.Models.fM11 g (val (X cs) g z))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_M11).symm
  have e : val v_M11 g z=(((-6+((val (X cs) g z)*(25+((val (X cs) g z)*-30))))+(g*((35+((val (X cs) g z)*(-140+((val (X cs) g z)*180))))+(g*((-10+((val (X cs) g z)*(90+((val (X cs) g z)*-180))))+(g*(-30+((val (X cs) g z)*60))))))))*(1/120)) := by
    simpa only [r_M11,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,exact_frac 119 g z,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_M21 : Form:=(prod lawC (together (together (castP [-4]) (prod lawC (X cs) (together (castP [15]) (prod lawC (X cs) (castP [-15]))))) (prod lawC G (together (together (castP [33]) (prod lawC (X cs) (together (castP [-120]) (prod lawC (X cs) (castP [120]))))) (prod lawC G (together (together (castP [-45]) (prod lawC (X cs) (together (castP [210]) (prod lawC (X cs) (castP [-270]))))) (prod lawC G (together (together (castP [-10]) (prod lawC (X cs) (together (castP [-60]) (prod lawC (X cs) (castP [180]))))) (prod lawC G (together (castP [30]) (prod lawC (X cs) (castP [-60]))))))))))) (atom 119 [1] []))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_M21 : check (poly cs) 340 30 r_M21 v_M21=true:=by decide
def s_M21 (g z : K) : K:=(BlindProducts.Models.fM21 g (val (X cs) g z))
theorem h_M21 (g z : K) (p : Point cs g z) : val v_M21 g z=((BlindProducts.Models.fM21 g (val (X cs) g z))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_M21).symm
  have e : val v_M21 g z=(((-4+((val (X cs) g z)*(15+((val (X cs) g z)*-15))))+(g*((33+((val (X cs) g z)*(-120+((val (X cs) g z)*120))))+(g*((-45+((val (X cs) g z)*(210+((val (X cs) g z)*-270))))+(g*((-10+((val (X cs) g z)*(-60+((val (X cs) g z)*180))))+(g*(30+((val (X cs) g z)*-60))))))))))*(1/120)) := by
    simpa only [r_M21,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,exact_frac 119 g z,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
