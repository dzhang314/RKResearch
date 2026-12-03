module

public import RKCert.ReviewedNative.SDIRK8BlindReads28Page008

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_Q001 : Form:=(prod lawC (together (together (castP [-15]) (prod lawC (X cs) (together (castP [40]) (prod lawC (X cs) (castP [-28]))))) (prod lawC G (together (together (castP [280]) (prod lawC (X cs) (together (castP [-728]) (prod lawC (X cs) (castP [504]))))) (prod lawC G (together (together (castP [-1680]) (prod lawC (X cs) (together (castP [4368]) (prod lawC (X cs) (castP [-3080]))))) (prod lawC G (together (together (castP [4032]) (prod lawC (X cs) (together (castP [-10640]) (prod lawC (X cs) (castP [7840]))))) (prod lawC G (together (together (castP [-3640]) (prod lawC (X cs) (together (castP [10080]) (prod lawC (X cs) (castP [-8400]))))) (prod lawC G (together (castP [1120]) (prod lawC (X cs) (together (castP [-3360]) (prod lawC (X cs) (castP [3360]))))))))))))))) (atom 3359 [1] []))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_Q001 : check (poly cs) 348 32 r_Q001 v_Q001=true:=by decide
def s_Q001 (g z : K) : K:=(BlindProducts.Models.fQ001 g (val (X cs) g z))
theorem h_Q001 (g z : K) (p : Point cs g z) : val v_Q001 g z=((BlindProducts.Models.fQ001 g (val (X cs) g z))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_Q001).symm
  have e : val v_Q001 g z=(((-15+((val (X cs) g z)*(40+((val (X cs) g z)*-28))))+(g*((280+((val (X cs) g z)*(-728+((val (X cs) g z)*504))))+(g*((-1680+((val (X cs) g z)*(4368+((val (X cs) g z)*-3080))))+(g*((4032+((val (X cs) g z)*(-10640+((val (X cs) g z)*7840))))+(g*((-3640+((val (X cs) g z)*(10080+((val (X cs) g z)*-8400))))+(g*(1120+((val (X cs) g z)*(-3360+((val (X cs) g z)*3360))))))))))))))*(1/3360)) := by
    simpa only [r_Q001,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,exact_frac 3359 g z,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

def r_Q011 : Form:=(prod lawC (together (together (castP [-15]) (prod lawC (X cs) (castP [20]))) (prod lawC G (together (together (castP [380]) (prod lawC (X cs) (castP [-504]))) (prod lawC G (together (together (castP [-3388]) (prod lawC (X cs) (castP [4536]))) (prod lawC G (together (together (castP [13440]) (prod lawC (X cs) (castP [-18480]))) (prod lawC G (together (together (castP [-24360]) (prod lawC (X cs) (castP [35280]))) (prod lawC G (together (together (castP [18480]) (prod lawC (X cs) (castP [-30240]))) (prod lawC G (together (castP [-5040]) (prod lawC (X cs) (castP [10080]))))))))))))))) (atom 10079 [1] []))
set_option exponentiation.threshold 256 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_Q011 : check (poly cs) 211 6 r_Q011 v_Q011=true:=by decide
def s_Q011 (g z : K) : K:=(BlindProducts.Models.fQ011 g (val (X cs) g z))
theorem h_Q011 (g z : K) (p : Point cs g z) : val v_Q011 g z=((BlindProducts.Models.fQ011 g (val (X cs) g z))) := by
  have v:=(reflect_eq _ _ _ g z p.base c_Q011).symm
  have e : val v_Q011 g z=(((-15+((val (X cs) g z)*20))+(g*((380+((val (X cs) g z)*-504))+(g*((-3388+((val (X cs) g z)*4536))+(g*((13440+((val (X cs) g z)*-18480))+(g*((-24360+((val (X cs) g z)*35280))+(g*((18480+((val (X cs) g z)*-30240))+(g*(-5040+((val (X cs) g z)*10080))))))))))))))*(1/10080)) := by
    simpa only [r_Q011,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,g_val g z,exact_frac 10079 g z,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by rfl)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
