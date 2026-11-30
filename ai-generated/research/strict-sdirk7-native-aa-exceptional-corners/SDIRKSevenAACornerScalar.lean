module
public import SDIRKSevenAACornerBanks
public import SDIRKSevenAAExceptionalActual
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open scoped BigOperators Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- Fixed and common row triple: do not choose a rank witness at a
candidate root. -/
def aaExceptionalCornerDet (z u v : K) : K :=
  det3Vec (aaMinorCoeffs z u v (0,1))
    (aaMinorCoeffs z u v (1,0)) (aaMinorCoeffs z u v (1,1))

omit [CharZero K] in
/-- Division-free quadratic/linear Bézout check. Neither the exact
quadratic root nor a divide-by-slope step appears. -/
theorem no_monic_quad_linear {z a b c d : K}
    (hq : z^2-a*z+b=0) (hl : c*z+d=0)
    (hn : d^2+a*c*d+b*c^2≠0) : False := by
  have h : (d^2+a*c*d+b*c^2)=0 := by
    linear_combination c^2*hq-(c*z-c*a-d)*hl
  exact hn h

set_option maxHeartbeats 2500000 in
theorem aa_corner_Q11 (z : K) :
    120*causalQ z (arithmeticCoeffs 1) (arithmeticCoeffs 1)=z^2*cornerQ11 z := by
  norm_num [causalQ,arithmeticCoeffs,causalAdvance,betaCross,cornerQ11,
    Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.factorial]
  ring

set_option maxHeartbeats 6000000 in
theorem aa_corner_remainder11 (z : K) :
    aaExceptionalCornerDet z 1 1=
      cornerQ11 z*cornerDetQuot11 z+cornerRemScale11*cornerRem11 z := by
  norm_num [aaExceptionalCornerDet,det3Vec,aaMinorCoeffs,aaPair,aaAffineProduct,aaAffine,
    aaCornerBank_F1,aaCornerBank_R1,cornerF1,cornerR1,Pi.sub_apply,
    cornerQ11,cornerDetQuot11,cornerRem11,cornerRemScale11]
  ring

theorem no_AA_corner11 {z : K} (zn : z≠0)
    (q : causalQ z (arithmeticCoeffs 1) (arithmeticCoeffs 1)=0)
    (p : aaExceptionalCornerDet z 1 1=0) : False := by
  have eq := aa_corner_Q11 z
  rw [q,mul_zero] at eq
  have r := (mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero 2 zn)
  rw [aa_corner_remainder11,r,zero_mul,zero_add] at p
  have e := (mul_eq_zero.mp p).resolve_left (by norm_num [cornerRemScale11])
  unfold cornerQ11 at r
  unfold cornerRem11 at e
  apply no_monic_quad_linear (z:=z) (a:=10) (b:=20) (c:=(-5903:K)) (d:=(16320:K))
  · linear_combination r
  · linear_combination e
  · norm_num

set_option maxHeartbeats 2500000 in
theorem aa_corner_Q12 (z : K) :
    6*causalQ z (arithmeticCoeffs 1) (arithmeticCoeffs 2)=z*cornerQ12 z := by
  norm_num [causalQ,arithmeticCoeffs,causalAdvance,betaCross,cornerQ12,
    Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.factorial]
  ring

set_option maxHeartbeats 6000000 in
theorem aa_corner_remainder12 (z : K) :
    aaExceptionalCornerDet z 1 2=
      cornerQ12 z*cornerDetQuot12 z+cornerRemScale12*cornerRem12 z := by
  norm_num [aaExceptionalCornerDet,det3Vec,aaMinorCoeffs,aaPair,aaAffineProduct,aaAffine,
    aaCornerBank_F1,aaCornerBank_R2,cornerF1,cornerR2,Pi.sub_apply,
    cornerQ12,cornerDetQuot12,cornerRem12,cornerRemScale12]
  ring

theorem no_AA_corner12 {z : K} (zn : z≠0)
    (q : causalQ z (arithmeticCoeffs 1) (arithmeticCoeffs 2)=0)
    (p : aaExceptionalCornerDet z 1 2=0) : False := by
  have eq := aa_corner_Q12 z
  rw [q,mul_zero] at eq
  have r := (mul_eq_zero.mp eq.symm).resolve_left (zn)
  rw [aa_corner_remainder12,r,zero_mul,zero_add] at p
  have e := (mul_eq_zero.mp p).resolve_left (by norm_num [cornerRemScale12])
  unfold cornerQ12 at r
  unfold cornerRem12 at e
  apply no_monic_quad_linear (z:=z) (a:=8) (b:=12) (c:=(2788:K)) (d:=(-17925:K))
  · linear_combination r
  · linear_combination e
  · norm_num

set_option maxHeartbeats 2500000 in
theorem aa_corner_Q21 (z : K) :
    6*causalQ z (arithmeticCoeffs 2) (arithmeticCoeffs 1)=z*cornerQ21 z := by
  norm_num [causalQ,arithmeticCoeffs,causalAdvance,betaCross,cornerQ21,
    Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.factorial]
  ring

set_option maxHeartbeats 6000000 in
theorem aa_corner_remainder21 (z : K) :
    aaExceptionalCornerDet z 2 1=
      cornerQ21 z*cornerDetQuot21 z+cornerRemScale21*cornerRem21 z := by
  norm_num [aaExceptionalCornerDet,det3Vec,aaMinorCoeffs,aaPair,aaAffineProduct,aaAffine,
    aaCornerBank_F2,aaCornerBank_R1,cornerF2,cornerR1,Pi.sub_apply,
    cornerQ21,cornerDetQuot21,cornerRem21,cornerRemScale21]
  ring

theorem no_AA_corner21 {z : K} (zn : z≠0)
    (q : causalQ z (arithmeticCoeffs 2) (arithmeticCoeffs 1)=0)
    (p : aaExceptionalCornerDet z 2 1=0) : False := by
  have eq := aa_corner_Q21 z
  rw [q,mul_zero] at eq
  have r := (mul_eq_zero.mp eq.symm).resolve_left (zn)
  rw [aa_corner_remainder21,r,zero_mul,zero_add] at p
  have e := (mul_eq_zero.mp p).resolve_left (by norm_num [cornerRemScale21])
  unfold cornerQ21 at r
  unfold cornerRem21 at e
  apply no_monic_quad_linear (z:=z) (a:=8) (b:=12) (c:=(16054:K)) (d:=(-90591:K))
  · linear_combination r
  · linear_combination e
  · norm_num

set_option maxHeartbeats 2500000 in
theorem aa_corner_Q22 (z : K) :
    3*causalQ z (arithmeticCoeffs 2) (arithmeticCoeffs 2)=8*cornerQ22 z := by
  norm_num [causalQ,arithmeticCoeffs,causalAdvance,betaCross,cornerQ22,
    Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.factorial]
  ring

set_option maxHeartbeats 6000000 in
theorem aa_corner_remainder22 (z : K) :
    aaExceptionalCornerDet z 2 2=
      cornerQ22 z*cornerDetQuot22 z+cornerRemScale22*cornerRem22 z := by
  norm_num [aaExceptionalCornerDet,det3Vec,aaMinorCoeffs,aaPair,aaAffineProduct,aaAffine,
    aaCornerBank_F2,aaCornerBank_R2,cornerF2,cornerR2,Pi.sub_apply,
    cornerQ22,cornerDetQuot22,cornerRem22,cornerRemScale22]
  ring

theorem no_AA_corner22 {z : K} (zn : z≠0)
    (q : causalQ z (arithmeticCoeffs 2) (arithmeticCoeffs 2)=0)
    (p : aaExceptionalCornerDet z 2 2=0) : False := by
  have eq := aa_corner_Q22 z
  rw [q,mul_zero] at eq
  have r := (mul_eq_zero.mp eq.symm).resolve_left ((by norm_num : (8:K)≠0))
  rw [aa_corner_remainder22,r,zero_mul,zero_add] at p
  have e := (mul_eq_zero.mp p).resolve_left (by norm_num [cornerRemScale22])
  unfold cornerQ22 at r
  unfold cornerRem22 at e
  apply no_monic_quad_linear (z:=z) (a:=6) (b:=6) (c:=(323:K)) (d:=(-1528:K))
  · linear_combination r
  · linear_combination e
  · norm_num

/-- All four doubly exceptional stride pairs are incompatible with
the paid physical pencil, including opposite exceptional labels. -/
theorem no_AA_both_exceptional_contact {z u v : K}
    (h : AAVisiblePencilContact z u v) (hu : u=1 ∨ u=2) (hv : v=1 ∨ v=2) : False := by
  obtain ⟨σ,_,w⟩ := h.rows
  have d : aaExceptionalCornerDet z u v=0 :=
    aa_three_rows_det_zero _ _ _ σ (w (0,1)) (w (1,0)) (w (1,1))
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  exacts [no_AA_corner11 h.z0 h.q d,no_AA_corner12 h.z0 h.q d,
    no_AA_corner21 h.z0 h.q d,no_AA_corner22 h.z0 h.q d]

variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

theorem no_actual_all_live_AA_both_exceptional
    (ho : RKResearch.HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (hb : ∀ i,b i≠0)
    (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0)
    (hu : frontFirstGap γ A=1 ∨ frontFirstGap γ A=2)
    (hv : rearFirstGap γ A=1 ∨ rearFirstGap γ A=2) : False := by
  have s {w : K} (h : w=1 ∨ w=2) (i : Fin 3) : aaBankSeed w i≠0 := by
    rcases h with rfl|rfl
    exacts [aaCornerSeed_one_ne i,aaCornerSeed_two_ne i]
  exact no_AA_both_exceptional_contact
    (actual_aa_visible_contact_of_bank_seeds ho ha hd hγ hb hf hr (s hu) (s hv)) hu hv

#print axioms no_AA_both_exceptional_contact
#print axioms no_actual_all_live_AA_both_exceptional

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
