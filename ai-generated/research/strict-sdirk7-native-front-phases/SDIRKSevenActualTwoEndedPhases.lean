module
public import SDIRKSevenFrontPhases
public import SDIRKSevenRearVisibility
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Two-ended phase and scalar profile ingress with no assumed clocks -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8 → K} {γ : K}

/-- Both literal phases are classified from the original tableau even
when off-suffix weights are zero. -/
theorem actual_two_ended_phases (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (b5 : b 5≠0) :
    (FrontZeroPhase γ A ∨ FrontArithmeticPhase γ A) ∧
      (RearZeroPhase γ A b ∨ RearArithmeticPhase γ A b) :=
  ⟨actual_front_phase ho ha hd hγ,actual_rear_phase ho ha hd hγ b5⟩

theorem actual_two_ended_phases_of_visible (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (visible : weightedSeed A b≠0) :
    (FrontZeroPhase γ A ∨ FrontArithmeticPhase γ A) ∧
      (RearZeroPhase γ A b ∨ RearArithmeticPhase γ A b) :=
  ⟨actual_front_phase ho ha hd hγ,actual_rear_phase_of_visible ho ha hd hγ visible⟩

/-- The literal zero-tap normalized seed profile. It is minus twice the
zero-tap causal quadratic 1−2X+X²/2; this form uses no division. -/
def zeroSeedProfile (X : K) : K := 1+2*(X-1)-(X-1)^2

lemma front_bank_clock₀ (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0) :
    clock γ⁻¹ A 0=1 := by
  rw [clock_scale]
  change γ⁻¹*nodes A 0=1
  rw [clock₀ ha hd,inv_mul_cancel₀ hγ]

lemma front_bank_clock₁ (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0) :
    clock γ⁻¹ A 1=1+frontFirstGap γ A := by
  rw [clock_scale]
  change γ⁻¹*nodes A 1=_
  rw [actual_front_clock₁ ha hd hγ,←mul_assoc,inv_mul_cancel₀ hγ,one_mul]

lemma front_bank_clock₂ (hγ : γ≠0) : clock γ⁻¹ A 2=1+frontThirdGap γ A := by
  rw [clock_scale]
  change γ⁻¹*nodes A 2=_
  rw [actual_front_clock₂ hγ,←mul_assoc,inv_mul_cancel₀ hγ,one_mul]

/-- The normalized head seed is exactly the scalar Z profile on the
literal three head clocks, not on a chosen geometry. -/
theorem actual_front_zero_seed_profile (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (h : FrontZeroPhase γ A) (i : Fin 3) :
    frontQuad γ A i=zeroSeedProfile (clock γ⁻¹ A (frontStage i)) := by
  fin_cases i
  · change frontQuad γ A 0=zeroSeedProfile (clock γ⁻¹ A 0)
    rw [h.seed0,front_bank_clock₀ ha hd hγ]
    unfold zeroSeedProfile
    ring
  · change frontQuad γ A 1=zeroSeedProfile (clock γ⁻¹ A 1)
    rw [h.seed1,front_bank_clock₁ ha hd hγ]
    unfold zeroSeedProfile arithmeticKappa
    ring
  · change frontQuad γ A 2=zeroSeedProfile (clock γ⁻¹ A 2)
    rw [h.seed2,front_bank_clock₂ hγ,h.third]
    unfold zeroSeedProfile arithmeticKappa
    ring

lemma rear_bank_clock₀ (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) : γ⁻¹*reflectedClock A 7=1 := by
  rw [(reflected_terminal_clocks ho ha hd hγ).1,inv_mul_cancel₀ hγ]

lemma rear_bank_clock₁ (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) :
    γ⁻¹*reflectedClock A 6=1+rearFirstGap γ A := by
  rw [(reflected_terminal_clocks ho ha hd hγ).2,mul_add,inv_mul_cancel₀ hγ]
  unfold rearFirstGap
  rw [div_eq_inv_mul]

lemma rear_bank_clock₂ (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) :
    γ⁻¹*reflectedClock A 5=1+rearThirdGap γ A := by
  have e := (terminal_chronology ho ha hd hγ).2.2.1
  have y : reflectedClock A 5=γ+(nodes A 7-nodes A 5) := by
    change 1-nodes A 5=_
    linear_combination -e
  rw [y,mul_add,inv_mul_cancel₀ hγ]
  unfold rearThirdGap
  rw [div_eq_inv_mul]

/-- The normalized raw D₂ tail reads equal the Z profile on their actual
reflected clocks; this does not require visibility of the original seed. -/
theorem actual_rear_zero_seed_profile (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (h : RearZeroPhase γ A b) (i : Fin 3) :
    rearQuad γ A b i=zeroSeedProfile (γ⁻¹*reflectedClock A (rearStage i)) := by
  fin_cases i
  · change rearQuad γ A b 0=zeroSeedProfile (γ⁻¹*reflectedClock A 7)
    rw [h.seed0,rear_bank_clock₀ ho ha hd hγ]
    unfold zeroSeedProfile
    ring
  · change rearQuad γ A b 1=zeroSeedProfile (γ⁻¹*reflectedClock A 6)
    rw [h.seed1,rear_bank_clock₁ ho ha hd hγ]
    unfold zeroSeedProfile arithmeticKappa
    ring
  · change rearQuad γ A b 2=zeroSeedProfile (γ⁻¹*reflectedClock A 5)
    rw [h.seed2,rear_bank_clock₂ ho ha hd hγ,h.third]
    unfold zeroSeedProfile arithmeticKappa
    ring

/-- The two nonzero physical taps and a single visible weighted seed
suffice for the full arithmetic face. This does not assume all weights
or any of the four interior seed values are nonzero. -/
theorem actual_arithmetic_face_of_visible_taps
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (visible : weightedSeed A b≠0) (hF : frontNearTap γ A≠0) (hR : rearNearTap γ A b≠0) :
    ArithmeticFace γ⁻¹ (frontFirstGap γ A) (rearFirstGap γ A)
      (frontNearTap γ A) (rearNearTap γ A b) A := by
  have g7 := (terminal_seed_formula ho ha hd hγ).1 visible
  have b5 := actual_rear_weight_live_of_seed ho ha hd hγ g7
  have left := (actual_front_phase ho ha hd hγ).resolve_left (fun z => hF z.tapZero)
  have right := (actual_rear_phase ho ha hd hγ b5).resolve_left (fun z => hR z.tapZero)
  have rr := right.read
  rw [funext (actual_rearQuad_eq_seed ho ha hd hγ g7)] at rr
  exact ⟨(actual_front_local_reads ho ha hd hγ).first_ne,
    (actual_rear_local_reads ho ha hd hγ b5).first_ne,
    actual_front_arithmetic_clocks_of_tap ho ha hd hγ hF,
    actual_rear_arithmetic_clocks_of_tap ho ha hd hγ b5 hR,left.read,rr⟩

/-- A/A literal arithmetic clocks and seed laws on the all-active chart. -/
theorem actual_arithmetic_face_of_taps
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hb : ∀ i,b i≠0) (hF : frontNearTap γ A≠0) (hR : rearNearTap γ A b≠0) :
    ArithmeticFace γ⁻¹ (frontFirstGap γ A) (rearFirstGap γ A)
      (frontNearTap γ A) (rearNearTap γ A b) A := by
  rw [frontNearTap_eq_tableau,rearNearTap_eq_tableau hγ (hb 5)]
  exact actual_arithmetic_face ho ha hd hγ hb (actual_front_arithmetic_clocks_of_tap ho ha hd hγ hF)
    (actual_rear_arithmetic_clocks_of_tap ho ha hd hγ (hb 5) hR)

variable [CharZero K]

theorem zeroSeedProfile_eq_causal (X : K) :
    zeroSeedProfile X=(-2)*(1-2*X+X^2/2) := by
  unfold zeroSeedProfile
  ring

/-- The exact characteristic-zero doubled Legendre obstruction on the
actual A/A branch, with neither chronological bank assumed. -/
theorem actual_AA_certificate_projection_of_taps
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hb : ∀ i,b i≠0) (hF : frontNearTap γ A≠0) (hR : rearNearTap γ A b≠0)
    (f1 : seed γ⁻¹ A 1≠0) (f2 : seed γ⁻¹ A 2≠0)
    (r6 : seed γ⁻¹ A 6≠0) (r5 : seed γ⁻¹ A 5≠0) :
    let u := frontFirstGap γ A
    let v := rearFirstGap γ A
    certificateD 0 γ⁻¹ u v*certificateD 1 γ⁻¹ v u+
      certificateD 1 γ⁻¹ u v*certificateD 0 γ⁻¹ v u=0 :=
  actual_certificate_projection_of_rear_tap ho ha hd hγ hb
    (actual_front_arithmetic_clocks_of_tap ho ha hd hγ hF) hR f1 f2 r6 r5

#print axioms actual_two_ended_phases_of_visible
#print axioms actual_front_zero_seed_profile
#print axioms actual_rear_zero_seed_profile
#print axioms actual_arithmetic_face_of_visible_taps
#print axioms actual_arithmetic_face_of_taps
#print axioms actual_AA_certificate_projection_of_taps

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
