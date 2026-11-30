module
public import SDIRKSevenScalarCrossContacts
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Exact finite contacts after the original supported word calculation -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- Reflect the scalar beta form, not the ordinary order of a tableau. -/
structure CausalReflection (z : K) (h k : Fin 3 → K) : Prop where
  Q : causalQ z k h=causalQ z h k
  T : causalT z k h=causalT z h k
  L : causalL z k h=causalT z h k-causalM z h k
  M : causalM z k h=causalT z h k-causalL z h k
  S0 : betaCross z k h 0=betaCross z h k 0
  S1 : betaCross z k h 1=betaCross z h k 0-betaCross z h k 1
  S2 : betaCross z k h 2=betaCross z h k 0-2*betaCross z h k 1+betaCross z h k 2

set_option maxHeartbeats 3000000 in
theorem causal_reflection (z : K) (h k : Fin 3 → K) : CausalReflection z h k := by
  constructor
  all_goals
    norm_num [causalQ,causalT,causalL,causalM,betaCross,causalAdvance,
      Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.factorial]
    ring

theorem causalP_swap (z : K) (h k : Fin 3 → K) : causalP z k h=causalP z h k := by
  have e := causal_reflection z h k
  unfold causalP
  rw [e.S2,e.S1,e.S0,e.T,e.L,e.M]
  ring

/-- The fixed zero-phase polynomial coefficients. -/
def zeroCausalCoeffs : Fin 3 → K := ![1,-2,1/2]

def zzQ (z : K) : K :=
  z^6-42*z^5+630*z^4-4200*z^3+12600*z^2-15120*z+5040

def zzR (z : K) : K :=
  1639*z^5-39460*z^4+322200*z^3-1068000*z^2+1344600*z-456480

def zzQuot (z : K) : K :=
  3*z^8-144*z^7+2712*z^6-25920*z^5+135488*z^4-391104*z^3+
    555072*z^2-959616*z-10124352

theorem zz_Q_eq (z : K) :
    5040*causalQ z zeroCausalCoeffs zeroCausalCoeffs=zzQ z := by
  norm_num [causalQ,zeroCausalCoeffs,causalAdvance,betaCross,zzQ,
    Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.factorial]
  ring

set_option maxHeartbeats 3900000 in
theorem zz_P_remainder (z : K) :
    6096384000*causalP z zeroCausalCoeffs zeroCausalCoeffs=
      zzQuot z*zzQ z-112896*zzR z := by
  norm_num [causalP,causalT,causalL,causalM,zeroCausalCoeffs,causalAdvance,betaCross,
    zzQuot,zzQ,zzR,Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.factorial]
  ring

omit [CharZero K] in
/-- A short integral Bézout identity for the literal Z/Z fiber. -/
theorem zz_bezout (z : K) :
    (64050481*z^4-1522851538*z^3+12097628736*z^2-37355458410*z+36913137648)*zzQ z-
    (39079*z^5-1629600*z^4+24108558*z^3-156038538*z^2+434621412*z-407557764)*zzR z
      =245635200 := by
  unfold zzQ zzR
  ring

theorem no_zero_zero_contacts (z : K)
    (hQ : causalQ z zeroCausalCoeffs zeroCausalCoeffs=0)
    (hP : causalP z zeroCausalCoeffs zeroCausalCoeffs=0) : False := by
  have q := zz_Q_eq z
  rw [hQ,mul_zero] at q
  have p := zz_P_remainder z
  rw [hP,q.symm,mul_zero,mul_zero,zero_sub] at p
  have r : zzR z=0 := by
    have e : (112896:K)*zzR z=0 := by linear_combination p
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  have e := zz_bezout z
  rw [q.symm,r,mul_zero,mul_zero,sub_self] at e
  exact (by norm_num : (245635200:K)≠0) e.symm

variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8 → K} {γ : K}

/-- Actual Z/Z is impossible in characteristic zero. The two hypotheses
are raw zero taps, so no support mask or literal live third weight is
required for this conclusion. -/
theorem no_actual_ZZ (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (hf : A 2 1=0) (hr : A 6 5=0) : False := by
  have e := actual_causal_QP ho ha hd hγ false false hf hr
  change causalQ γ⁻¹ (causalPhaseCoeffs (frontFirstGap γ A) false)
      (causalPhaseCoeffs (rearFirstGap γ A) false)=0 ∧
    causalP γ⁻¹ (causalPhaseCoeffs (frontFirstGap γ A) false)
      (causalPhaseCoeffs (rearFirstGap γ A) false)=0 at e
  rw [Z_causal_coeffs,Z_causal_coeffs] at e
  exact no_zero_zero_contacts γ⁻¹ e.1 e.2

/-- Mixed-phase scalar interface, with the zero polynomial placed first.
The original endpoint orientation is unchanged in the physical proof. -/
theorem actual_ZA_scalar_contact (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (hf : A 2 1=0)
    (b5 : b 5≠0) (hr : rearNearTap γ A b≠0) :
    let v := rearFirstGap γ A
    causalQ γ⁻¹ zeroCausalCoeffs (arithmeticCoeffs v)=0 ∧
      causalP γ⁻¹ zeroCausalCoeffs (arithmeticCoeffs v)=0 := by
  have h := actual_causal_QP ho ha hd hγ false true hf ⟨b5,hr⟩
  change causalQ γ⁻¹ (causalPhaseCoeffs (frontFirstGap γ A) false)
      (causalPhaseCoeffs (rearFirstGap γ A) true)=0 ∧
    causalP γ⁻¹ (causalPhaseCoeffs (frontFirstGap γ A) false)
      (causalPhaseCoeffs (rearFirstGap γ A) true)=0 at h
  rwa [A_causal_coeffs,Z_causal_coeffs] at h

theorem actual_AZ_scalar_contact (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (hf : frontNearTap γ A≠0) (hr : A 6 5=0) :
    let u := frontFirstGap γ A
    causalQ γ⁻¹ zeroCausalCoeffs (arithmeticCoeffs u)=0 ∧
      causalP γ⁻¹ zeroCausalCoeffs (arithmeticCoeffs u)=0 := by
  have h := actual_causal_QP ho ha hd hγ true false hf hr
  change causalQ γ⁻¹ (causalPhaseCoeffs (frontFirstGap γ A) true)
      (causalPhaseCoeffs (rearFirstGap γ A) false)=0 ∧
    causalP γ⁻¹ (causalPhaseCoeffs (frontFirstGap γ A) true)
      (causalPhaseCoeffs (rearFirstGap γ A) false)=0 at h
  rw [A_causal_coeffs,Z_causal_coeffs] at h
  exact ⟨(causal_reflection γ⁻¹ (arithmeticCoeffs (frontFirstGap γ A)) zeroCausalCoeffs).Q.trans h.1,
    (causalP_swap γ⁻¹ (arithmeticCoeffs (frontFirstGap γ A)) zeroCausalCoeffs).trans h.2⟩

#print axioms no_actual_ZZ
#print axioms actual_ZA_scalar_contact
#print axioms actual_AZ_scalar_contact

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
