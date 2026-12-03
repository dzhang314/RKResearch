module

public import RKCert.ReviewedNative.SDIRK8BlindReads28Page019

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

def r_square0 : Form:=(prod lawC (castP [1]) (together (together (prod lawC (pw lawC v_C0 2) v_Q000) (smul (2) (smul (-1) (prod lawC (prod lawC v_C0 v_C1) v_Q010)))) (prod lawC (pw lawC v_C1 2) v_Q110)))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_square0 : check (poly cs) 339 34 r_square0 sample_sq0=true:=by decide
def s_square0 (g z : K) : K:=(BlindProducts.Ksquare g (val (X cs) g z) 0)
theorem h_square0 (g z : K) (p : Point cs g z) : val sample_sq0 g z=((BlindProducts.Ksquare g (val (X cs) g z) 0)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_square0).symm
  have e : val sample_sq0 g z=(1*(((((BlindProducts.Models.fC0 g (val (X cs) g z))^2)*(BlindProducts.Models.fQ000 g (val (X cs) g z)))+((2:K)*((-1:K)*(((BlindProducts.Models.fC0 g (val (X cs) g z))*(BlindProducts.Models.fC1 g (val (X cs) g z)))*(BlindProducts.Models.fQ010 g (val (X cs) g z))))))+(((BlindProducts.Models.fC1 g (val (X cs) g z))^2)*(BlindProducts.Models.fQ110 g (val (X cs) g z))))) := by
    simpa only [r_square0,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,int_val,h_C0 g z p,h_Q000 g z p,h_C1 g z p,h_Q010 g z p,h_Q110 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by simp only [BlindProducts.Ksquare,ShiftedProbes.squareTrace,BlindProducts.Models.eqC0 g (val (X cs) g z),BlindProducts.Models.eqC1 g (val (X cs) g z),BlindProducts.Models.eqQ000 g (val (X cs) g z),BlindProducts.Models.eqQ010 g (val (X cs) g z),BlindProducts.Models.eqQ110 g (val (X cs) g z)]; ring)

def r_square1 : Form:=(prod lawC (smul (-1) ivg) (together (together (prod lawC (pw lawC v_C0 2) v_Q001) (smul (2) (smul (-1) (prod lawC (prod lawC v_C0 v_C1) v_Q011)))) (prod lawC (pw lawC v_C1 2) v_Q111)))
set_option exponentiation.threshold 512 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem c_square1 : check (poly cs) 416 61 r_square1 sample_sq1=true:=by decide
def s_square1 (g z : K) : K:=(BlindProducts.Ksquare g (val (X cs) g z) 1)
theorem h_square1 (g z : K) (p : Point cs g z) : val sample_sq1 g z=((BlindProducts.Ksquare g (val (X cs) g z) 1)) := by
  have v:=(reflect_eq _ _ _ g z p.base c_square1).symm
  have e : val sample_sq1 g z=(((-1:K)*(g⁻¹))*(((((BlindProducts.Models.fC0 g (val (X cs) g z))^2)*(BlindProducts.Models.fQ001 g (val (X cs) g z)))+((2:K)*((-1:K)*(((BlindProducts.Models.fC0 g (val (X cs) g z))*(BlindProducts.Models.fC1 g (val (X cs) g z)))*(BlindProducts.Models.fQ011 g (val (X cs) g z))))))+(((BlindProducts.Models.fC1 g (val (X cs) g z))^2)*(BlindProducts.Models.fQ111 g (val (X cs) g z))))) := by
    simpa only [r_square1,minus_val,together_val,prod_val _ _ _ _ _ p.upper,smul_val,pw_val _ _ 2 _ _ p.upper,int_val,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,inv_true g z p,h_C0 g z p,h_Q001 g z p,h_C1 g z p,h_Q011 g z p,h_Q111 g z p,Nat.reduceAdd,Nat.cast_ofNat] using v
  exact e.trans (by simp only [BlindProducts.Ksquare,ShiftedProbes.squareTrace,BlindProducts.Models.eqC0 g (val (X cs) g z),BlindProducts.Models.eqC1 g (val (X cs) g z),BlindProducts.Models.eqQ001 g (val (X cs) g z),BlindProducts.Models.eqQ011 g (val (X cs) g z),BlindProducts.Models.eqQ111 g (val (X cs) g z)]; ring)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
