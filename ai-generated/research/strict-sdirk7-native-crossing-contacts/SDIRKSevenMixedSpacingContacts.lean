module
public import SDIRKSevenExactCrossContacts
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The two exact mixed quartic contacts and their actual clock collisions -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- Reflect only the scalar contact equations and their actual marked
values. This lemma asserts nothing about a reflected tableau. -/
theorem ScalarCrossContacts.reflected {z a c : K} {h k : Fin 3 → K}
    (x : ScalarCrossContacts z a c h k) : ScalarCrossContacts z (z-c) (z-a) k h := by
  have r := causal_reflection z h k
  refine ⟨r.Q.trans x.nn,?_,?_,?_⟩
  · rw [r.L,r.T]
    linear_combination -x.nx
  · rw [r.M,r.T]
    linear_combination -x.xn
  · rw [r.S2,r.S1,r.S0]
    linear_combination x.xx

def mixedF₁ (z : K) : K := z^4-24*z^3+180*z^2-480*z+360

def mixedF₂ (z : K) : K := z^4-20*z^3+120*z^2-240*z+120

def mixedT₁ (z : K) : K := z^3-15*z^2+60*z-60

def mixedT₂ (z : K) : K := z^3-12*z^2+36*z-24

set_option maxHeartbeats 4000000 in
theorem mixed_one_values (z : K) :
    720*causalQ z zeroCausalCoeffs (arithmeticCoeffs 1)=z*mixedF₁ z ∧
    120*causalT z zeroCausalCoeffs (arithmeticCoeffs 1)=z*mixedT₁ z ∧
    z*causalM z zeroCausalCoeffs (arithmeticCoeffs 1)-
      (z-2)*causalT z zeroCausalCoeffs (arithmeticCoeffs 1)=
        -2*causalQ z zeroCausalCoeffs (arithmeticCoeffs 1) := by
  refine ⟨?_,?_,?_⟩
  all_goals
    norm_num [causalQ,causalT,causalM,causalAdvance,betaCross,zeroCausalCoeffs,
      arithmeticCoeffs,mixedF₁,mixedT₁,Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.factorial]
    ring

set_option maxHeartbeats 4000000 in
theorem mixed_two_values (z : K) :
    30*causalQ z zeroCausalCoeffs (arithmeticCoeffs 2)=mixedF₂ z ∧
    6*causalT z zeroCausalCoeffs (arithmeticCoeffs 2)=mixedT₂ z ∧
    z*causalM z zeroCausalCoeffs (arithmeticCoeffs 2)-
      (z-1)*causalT z zeroCausalCoeffs (arithmeticCoeffs 2)=
        -causalQ z zeroCausalCoeffs (arithmeticCoeffs 2) := by
  refine ⟨?_,?_,?_⟩
  all_goals
    norm_num [causalQ,causalT,causalM,causalAdvance,betaCross,zeroCausalCoeffs,
      arithmeticCoeffs,mixedF₂,mixedT₂,Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.factorial]
    ring

omit [CharZero K] in
lemma mixed_one_bezout (z : K) :
    (-z^2+12*z-27)*mixedF₁ z+(z^3-21*z^2+120*z-168)*mixedT₁ z=360 := by
  unfold mixedF₁ mixedT₁
  ring

omit [CharZero K] in
lemma mixed_two_bezout (z : K) :
    (-z^2+10*z-18)*mixedF₂ z+(z^3-18*z^2+86*z-96)*mixedT₂ z=144 := by
  unfold mixedF₂ mixedT₂
  ring

/-- At arithmetic stride one the mixed contact gives the actual quartic
and an earned, nonsingular center value z−2. -/
theorem mixed_one_center {z a c : K} (hz : z≠0)
    (h : ScalarCrossContacts z a c zeroCausalCoeffs (arithmeticCoeffs 1)) :
    mixedF₁ z=0 ∧ c=z-2 := by
  obtain ⟨q,t,e⟩ := mixed_one_values z
  rw [h.nn,mul_zero] at q
  have F : mixedF₁ z=0 := (mul_eq_zero.mp q.symm).resolve_left hz
  have nt : causalT z zeroCausalCoeffs (arithmeticCoeffs 1)≠0 := by
    intro t0
    rw [t0,mul_zero] at t
    have t0' := (mul_eq_zero.mp t.symm).resolve_left hz
    have b := mixed_one_bezout z
    rw [F,t0',mul_zero,mul_zero,zero_add] at b
    exact (by norm_num : (360:K)≠0) b.symm
  rw [h.nn,mul_zero,h.nx] at e
  have r : (c-(z-2))*causalT z zeroCausalCoeffs (arithmeticCoeffs 1)=0 := by
    linear_combination e
  exact ⟨F,sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_right nt)⟩

theorem mixed_two_center {z a c : K}
    (h : ScalarCrossContacts z a c zeroCausalCoeffs (arithmeticCoeffs 2)) :
    mixedF₂ z=0 ∧ c=z-1 := by
  obtain ⟨q,t,e⟩ := mixed_two_values z
  rw [h.nn,mul_zero] at q
  have F := q.symm
  have nt : causalT z zeroCausalCoeffs (arithmeticCoeffs 2)≠0 := by
    intro t0
    rw [t0,mul_zero] at t
    have b := mixed_two_bezout z
    rw [F,t.symm,mul_zero,mul_zero,zero_add] at b
    exact (by norm_num : (144:K)≠0) b.symm
  rw [h.nn,neg_zero,h.nx] at e
  have r : (c-(z-1))*causalT z zeroCausalCoeffs (arithmeticCoeffs 2)=0 := by
    linear_combination e
  exact ⟨F,sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_right nt)⟩

variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8 → K} {γ : K}

theorem actual_ZA_spacing_one_alias
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hf : A 2 1=0) (b5 : b 5≠0) (hr : rearNearTap γ A b≠0) (hv : rearFirstGap γ A=1) :
    mixedF₁ γ⁻¹=0 ∧ clock γ⁻¹ A 4=clock γ⁻¹ A 6 := by
  have h := actual_scalar_cross_contacts ho ha hd hγ false true hf ⟨b5,hr⟩
  rw [Z_causal_coeffs,A_causal_coeffs,hv] at h
  obtain ⟨q,c⟩ := mixed_one_center (inv_ne_zero hγ) h
  have e := actual_rear_arithmetic_clocks_of_tap ho ha hd hγ b5 hr (1:Fin 3)
  change clock γ⁻¹ A 6=γ⁻¹-1-((1:Fin 3).val:K)*rearFirstGap γ A at e
  rw [hv,show (1:Fin 3).val=1 by decide,Nat.cast_one,one_mul] at e
  refine ⟨q,?_⟩
  linear_combination c-e

theorem actual_ZA_spacing_two_alias
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hf : A 2 1=0) (b5 : b 5≠0) (hr : rearNearTap γ A b≠0) (hv : rearFirstGap γ A=2) :
    mixedF₂ γ⁻¹=0 ∧ clock γ⁻¹ A 4=clock γ⁻¹ A 7 := by
  have h := actual_scalar_cross_contacts ho ha hd hγ false true hf ⟨b5,hr⟩
  rw [Z_causal_coeffs,A_causal_coeffs,hv] at h
  obtain ⟨q,c⟩ := mixed_two_center h
  have e := actual_rear_arithmetic_clocks_of_tap ho ha hd hγ b5 hr (0:Fin 3)
  change clock γ⁻¹ A 7=γ⁻¹-1-((0:Fin 3).val:K)*rearFirstGap γ A at e
  rw [show (0:Fin 3).val=0 by decide,Nat.cast_zero,zero_mul,sub_zero] at e
  exact ⟨q,c.trans e.symm⟩

theorem actual_AZ_spacing_one_alias
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hf : frontNearTap γ A≠0) (hr : A 6 5=0) (hu : frontFirstGap γ A=1) :
    mixedF₁ γ⁻¹=0 ∧ clock γ⁻¹ A 3=clock γ⁻¹ A 1 := by
  have h := actual_scalar_cross_contacts ho ha hd hγ true false hf hr
  rw [Z_causal_coeffs,A_causal_coeffs,hu] at h
  obtain ⟨q,c⟩ := mixed_one_center (inv_ne_zero hγ) h.reflected
  have e := front_bank_clock₁ ha hd hγ
  rw [hu] at e
  refine ⟨q,?_⟩
  linear_combination -c-e

theorem actual_AZ_spacing_two_alias
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hf : frontNearTap γ A≠0) (hr : A 6 5=0) (hu : frontFirstGap γ A=2) :
    mixedF₂ γ⁻¹=0 ∧ clock γ⁻¹ A 3=clock γ⁻¹ A 0 := by
  have h := actual_scalar_cross_contacts ho ha hd hγ true false hf hr
  rw [Z_causal_coeffs,A_causal_coeffs,hu] at h
  obtain ⟨q,c⟩ := mixed_two_center h.reflected
  have e := front_bank_clock₀ ha hd hγ
  refine ⟨q,?_⟩
  linear_combination -c-e

#print axioms ScalarCrossContacts.reflected
#print axioms actual_ZA_spacing_one_alias
#print axioms actual_ZA_spacing_two_alias
#print axioms actual_AZ_spacing_one_alias
#print axioms actual_AZ_spacing_two_alias

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
