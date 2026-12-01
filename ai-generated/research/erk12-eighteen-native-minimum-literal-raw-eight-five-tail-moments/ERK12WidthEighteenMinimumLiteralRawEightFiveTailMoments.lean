module
public import ERK12WidthEighteenMinimumLiteralRawEightFiveTailTransport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

def rawEightNormalizedBlockTap (A : Matrix (Fin 18) (Fin 18) K)
    (b : Fin 18→K) (x : K) (i : Fin 18) : K :=
  originalAllowedBlockTap A b x i*(b i*reflectedClock A i)/originalAllowedBlockMass A b x b

def rawEightNormalizedTailRow (A : Matrix (Fin 18) (Fin 18) K)
    (b w : Fin 18→K) (i : Fin 18) : K :=
  w i/(b i*reflectedClock A i)

theorem raw_eight_normalized_tap_zero_of_actual_zero {x : K} {i : Fin 18}
    (zero : originalAllowedBlockTap A b x i=0) :
    rawEightNormalizedBlockTap A b x i=0 := by
  rw [rawEightNormalizedBlockTap,zero,zero_mul,zero_div]

theorem original_allowed_block_mass_sub
    (x : K) (u v : Fin 18→K) :
    originalAllowedBlockMass A b x (u-v)=originalAllowedBlockMass A b x u-
      originalAllowedBlockMass A b x v := by
  simp only [originalAllowedBlockMass,Pi.sub_apply,Finset.sum_sub_distrib]

private theorem original_allowed_block_mass_smul_local
    (x c : K) (u : Fin 18→K) :
    originalAllowedBlockMass A b x (c • u)=c*originalAllowedBlockMass A b x u := by
  simp only [originalAllowedBlockMass,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]

theorem original_allowed_block_weighted_power_exact (x : K) (k : ℕ) :
    originalAllowedBlockMass A b x (fun i=>b i*(reflectedClock A i)^k)=
      (1-x)^k*originalAllowedBlockMass A b x b := by
  simp only [originalAllowedBlockMass,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have y : reflectedClock A i=1-x := by
    change (1:K)-nodes A i=1-x
    rw [(mem_originalAllowedClockPool.mp hi).2]
  rw [y]
  exact mul_comm _ _

/-- Cancel just the proved nonzero pointwise denominator without
factoring it or altering the signed block-weight denominator. -/
theorem original_raw_eight_paid_ratio_factor (l w d B : K) (d0 : d≠0) :
    (l*d/B)*(w/d)=(l*w)/B := by
  calc
    _=(l/B)*((w/d)*d) := by ring
    _=_ := by rw [div_mul_cancel₀ w d0]; ring

/-- Normalize the entire literal late block transpose mass by
its nonzero signed ordinary weight. Each tail row denominator
is its own nonzero b_i times reflected clock, not the block mass. -/
theorem original_raw_eight_normalized_transpose_mass
    (strict : ∀ i j,i≤j → A i j=0) {x : K}
    (late : originalAllowedClockPool A b x⊆originalRawEightFourNonunitTail)
    (B0 : originalAllowedBlockMass A b x b≠0)
    (r0 : b literalRawEightFourthLast18*reflectedClock A literalRawEightFourthLast18≠0)
    (q0 : b literalRawEightThirdLast18*reflectedClock A literalRawEightThirdLast18≠0)
    (p0 : b penultimate18*reflectedClock A penultimate18≠0)
    (w : Fin 18→K) (terminal : w (Fin.last 17)=0) :
    originalAllowedBlockMass A b x (mat A.transpose w)/originalAllowedBlockMass A b x b=
      rawEightNormalizedBlockTap A b x literalRawEightFourthLast18*
        rawEightNormalizedTailRow A b w literalRawEightFourthLast18+
      rawEightNormalizedBlockTap A b x literalRawEightThirdLast18*
        rawEightNormalizedTailRow A b w literalRawEightThirdLast18+
      rawEightNormalizedBlockTap A b x penultimate18*rawEightNormalizedTailRow A b w penultimate18 := by
  rw [original_raw_eight_complete_tail_transpose_mass strict late w terminal]
  unfold rawEightNormalizedBlockTap rawEightNormalizedTailRow
  rw [original_raw_eight_paid_ratio_factor _ _ _ _ r0,
    original_raw_eight_paid_ratio_factor _ _ _ _ q0,original_raw_eight_paid_ratio_factor _ _ _ _ p0]
  simp only [add_div]

/-- Exact shifted moments supplied by the real original weighted
seed rows on an entire late block. The first index is k+1≥1,
so the only physical terminal contribution is zero by y_t=0. -/
theorem original_raw_eight_normalized_reflected_seed_mass
    (strict : ∀ i j,i≤j → A i j=0) {x : K}
    (late : originalAllowedClockPool A b x⊆originalRawEightFourNonunitTail)
    (B0 : originalAllowedBlockMass A b x b≠0)
    (terminal : reflectedClock A (Fin.last 17)=0) (k : ℕ) :
    originalAllowedBlockMass A b x (reflectedStageRow A b (k+1))/originalAllowedBlockMass A b x b=
      ((k+2:ℕ):K)*
        (rawEightNormalizedBlockTap A b x literalRawEightFourthLast18*
            (reflectedClock A literalRawEightFourthLast18)^k+
          rawEightNormalizedBlockTap A b x literalRawEightThirdLast18*
            (reflectedClock A literalRawEightThirdLast18)^k+
          rawEightNormalizedBlockTap A b x penultimate18*(reflectedClock A penultimate18)^k)-
        (1-x)^(k+2) := by
  let w : Fin 18→K := fun i=>b i*(reflectedClock A i)^(k+1)
  have endW : w (Fin.last 17)=0 := by
    change b (Fin.last 17)*(reflectedClock A (Fin.last 17))^(k+1)=0
    rw [terminal,zero_pow (Nat.succ_ne_zero k),mul_zero]
  have form : reflectedStageRow A b (k+1)=
      ((k+2:ℕ):K) • mat A.transpose w - (fun i=>b i*(reflectedClock A i)^(k+2)) := rfl
  rw [form,original_allowed_block_mass_sub,original_allowed_block_mass_smul_local,
    original_allowed_block_weighted_power_exact,
    original_raw_eight_complete_tail_transpose_mass strict late w endW]
  unfold rawEightNormalizedBlockTap
  simp only [w,pow_succ]
  field_simp [B0]

theorem original_raw_eight_cubic_step_two (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) :
    rawEightJ A b∈primitiveBack A b 2 :=
  adjointFlag_credit (monomialCredit A b) 1 (monomial_mem_credit (A:=A) (b:=b) 1 2 (by decide))

theorem original_raw_eight_quartic_step_three (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) :
    reflectedStageRow A b 3∈primitiveBack A b 3 :=
  adjointFlag_credit (monomialCredit A b) 2 (monomial_mem_credit (A:=A) (b:=b) 2 3 (by decide))

#print axioms original_raw_eight_paid_ratio_factor
#print axioms original_raw_eight_normalized_transpose_mass
#print axioms original_raw_eight_normalized_reflected_seed_mass
#print axioms original_raw_eight_cubic_step_two
#print axioms original_raw_eight_quartic_step_three

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
