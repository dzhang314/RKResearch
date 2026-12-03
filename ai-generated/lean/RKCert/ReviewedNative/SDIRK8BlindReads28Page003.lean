module

public import RKCert.ReviewedNative.SDIRK8BlindReads28Page002

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_M02 : Form:=(prod lawC (together (together (castP [4]) (prod lawC (X cs) (together (castP [-25]) (prod lawC (X cs) (castP [60]))))) (prod lawC G (together (together (castP [-15]) (prod lawC (X cs) (together (castP [80]) (prod lawC (X cs) (castP [-180]))))) (prod lawC G (together (together (castP [20]) (prod lawC (X cs) (together (castP [-90]) (prod lawC (X cs) (castP [180]))))) (prod lawC G (together (castP [30]) (prod lawC (X cs) (castP [-60]))))))))) (atom 119 [1] []))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_M02 : check (poly cs) 337 29 r_M02 v_M02=true:=by decide
def s_M02 (g z : K) : K:=(BlindProducts.Models.fM02 g (val (X cs) g z))
theorem h_M02 (g z : K) (p : Point cs g z) : val v_M02 g z=((BlindProducts.Models.fM02 g (val (X cs) g z))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_M02).symm
  have e : val v_M02 g z=(((4+((val (X cs) g z)*(-25+((val (X cs) g z)*60))))+(g*((-15+((val (X cs) g z)*(80+((val (X cs) g z)*-180))))+(g*((20+((val (X cs) g z)*(-90+((val (X cs) g z)*180))))+(g*(30+((val (X cs) g z)*-60))))))))*(1/120)) := by
    simpa only [r_M02,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,exact_frac 119 g z,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_M12 : Form:=(prod lawC (together (together (castP [2]) (prod lawC (X cs) (together (castP [-10]) (prod lawC (X cs) (castP [15]))))) (prod lawC G (together (together (castP [-14]) (prod lawC (X cs) (together (castP [70]) (prod lawC (X cs) (castP [-120]))))) (prod lawC G (together (together (castP [35]) (prod lawC (X cs) (together (castP [-160]) (prod lawC (X cs) (castP [270]))))) (prod lawC G (together (together (castP [0]) (prod lawC (X cs) (together (castP [60]) (prod lawC (X cs) (castP [-180]))))) (prod lawC G (together (castP [-30]) (prod lawC (X cs) (castP [60]))))))))))) (atom 119 [1] []))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_M12 : check (poly cs) 340 30 r_M12 v_M12=true:=by decide
def s_M12 (g z : K) : K:=(BlindProducts.Models.fM12 g (val (X cs) g z))
theorem h_M12 (g z : K) (p : Point cs g z) : val v_M12 g z=((BlindProducts.Models.fM12 g (val (X cs) g z))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_M12).symm
  have e : val v_M12 g z=(((2+((val (X cs) g z)*(-10+((val (X cs) g z)*15))))+(g*((-14+((val (X cs) g z)*(70+((val (X cs) g z)*-120))))+(g*((35+((val (X cs) g z)*(-160+((val (X cs) g z)*270))))+(g*((0+((val (X cs) g z)*(60+((val (X cs) g z)*-180))))+(g*(-30+((val (X cs) g z)*60))))))))))*(1/120)) := by
    simpa only [r_M12,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,exact_frac 119 g z,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
