module

public import SDIRKSevenQuarticOriginScalar
public import SDIRKSevenMixedSpacingContacts
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The two actual scalar exceptional contacts supply the paid mask -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open Polynomial
open scoped BigOperators

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 3600000 in
private theorem quartic_a_identity (second : Bool) (z : K) :
    quarticA second z*causalT z zeroCausalCoeffs (arithmeticCoeffs (quarticStride second))-
      z*causalL z zeroCausalCoeffs (arithmeticCoeffs (quarticStride second))=
      (if second then (1:K)/90 else z/720)*quarticF second z := by
  cases second <;> norm_num [quarticA,quarticStride,quarticF,mixedF₁,mixedF₂,causalT,causalL,
    causalAdvance,betaCross,zeroCausalCoeffs,arithmeticCoeffs,Fin.sum_univ_succ,
    Fin.sum_univ_zero,Nat.factorial] <;> ring

/-- Genuine center reads under an exceptional contact. The only cancelled
factor is T, shown nonzero by the exact lower-degree integer identities. -/
theorem quartic_contact_centers (second : Bool) {z a c : K} (hz : z≠0)
    (h : ScalarCrossContacts z a c zeroCausalCoeffs (arithmeticCoeffs (quarticStride second))) :
    quarticF second z=0 ∧ a=quarticA second z ∧
      (originMask a (quarticRear second z)).eval c=0 := by
  have d := quartic_a_identity second z
  rw [h.xn,←sub_mul] at d
  cases second with
  | false =>
    change ScalarCrossContacts z a c zeroCausalCoeffs (arithmeticCoeffs 1) at h
    obtain ⟨F,cn⟩ := mixed_one_center hz h
    have nT : causalT z zeroCausalCoeffs (arithmeticCoeffs 1)≠0 := by
      intro e
      have p := (mixed_one_values z).2.1
      rw [e,mul_zero] at p
      have hzT := (mul_eq_zero.mp p.symm).resolve_left hz
      have q := mixed_one_bezout z
      rw [F,hzT,mul_zero,mul_zero,zero_add] at q
      exact (by norm_num : (360:K)≠0) q.symm
    change (quarticA false z-a)*causalT z zeroCausalCoeffs (arithmeticCoeffs 1)=
      (z/720)*mixedF₁ z at d
    rw [F,mul_zero] at d
    refine ⟨F,(sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_right nT)).symm,?_⟩
    have eq : (quarticRear false z) 1=z-2 := by norm_num [quarticRear,quarticStride] <;> ring
    rw [cn,←eq]
    exact originMask_at_rear a _ 1
  | true =>
    change ScalarCrossContacts z a c zeroCausalCoeffs (arithmeticCoeffs 2) at h
    obtain ⟨F,cn⟩ := mixed_two_center h
    have nT : causalT z zeroCausalCoeffs (arithmeticCoeffs 2)≠0 := by
      intro e
      have p := (mixed_two_values z).2.1
      rw [e,mul_zero] at p
      have q := mixed_two_bezout z
      rw [F,p.symm,mul_zero,mul_zero,zero_add] at q
      exact (by norm_num : (144:K)≠0) q.symm
    change (quarticA true z-a)*causalT z zeroCausalCoeffs (arithmeticCoeffs 2)=
      (1/90)*mixedF₂ z at d
    rw [F,mul_zero] at d
    refine ⟨F,(sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_right nT)).symm,?_⟩
    have eq : (quarticRear true z) 2=z-1 := by norm_num [quarticRear,quarticStride]
    rw [cn,←eq]
    exact originMask_at_rear a _ 2

#print axioms quartic_contact_centers

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
