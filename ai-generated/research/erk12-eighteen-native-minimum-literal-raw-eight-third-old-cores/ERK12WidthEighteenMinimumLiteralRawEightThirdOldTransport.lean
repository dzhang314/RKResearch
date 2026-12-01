module
public import ERK12WidthEighteenMinimumLiteralRawEightFiveTailMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

private theorem third_old_block_mass_smul
    (x c : K) (u : Fin 18→K) :
    originalAllowedBlockMass A b x (c • u)=c*originalAllowedBlockMass A b x u := by
  simp only [originalAllowedBlockMass,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]

/-- Full older-pool transport when its actual first allowed
coordinate is at or after physical index 12. This includes the
s donor and never ignores any prior allowed representative.
The original row's terminal read must vanish separately. -/
theorem original_raw_eight_third_old_transpose_mass
    (strict : ∀ i j,i≤j → A i j=0) {x : K}
    (early : ∀ i∈originalAllowedClockPool A b x,(12:ℕ) ≤ i.val)
    (w : Fin 18→K) (terminal : w (Fin.last 17)=0) :
    originalAllowedBlockMass A b x (mat A.transpose w)=
      originalAllowedBlockTap A b x literalRawEightFifthLast18*w literalRawEightFifthLast18+
      originalAllowedBlockTap A b x literalRawEightFourthLast18*w literalRawEightFourthLast18+
      originalAllowedBlockTap A b x literalRawEightThirdLast18*w literalRawEightThirdLast18+
      originalAllowedBlockTap A b x penultimate18*w penultimate18 := by
  classical
  let s := literalRawEightFifthLast18
  let r := literalRawEightFourthLast18
  let q := literalRawEightThirdLast18
  let p := penultimate18
  let U : Finset (Fin 18) := {s,r,q,p}
  let v := originalAllowedBlockTap A b x
  have outside (i : Fin 18) (_ : i∈Finset.univ) (absent : i∉U) : w i*v i=0 := by
    by_cases endrow : i=Fin.last 17
    · rw [endrow,terminal,zero_mul]
    have n13 : i.val≠13 := fun e=>absent (by
      have ei : i=s := Fin.ext e
      simp [U,ei])
    have n14 : i.val≠14 := fun e=>absent (by
      have ei : i=r := Fin.ext e
      simp [U,ei])
    have n15 : i.val≠15 := fun e=>absent (by
      have ei : i=q := Fin.ext e
      simp [U,ei])
    have n16 : i.val≠16 := fun e=>absent (by
      have ei : i=p := Fin.ext e
      simp [U,ei])
    have n17 : i.val≠17 := fun e=>endrow (Fin.ext e)
    have pre : i.val≤12 := by have := i.isLt; omega
    have zero : v i=0 := original_allowed_block_tap_zero_before strict
      (fun j hj=>show i.val≤j.val from pre.trans (early j hj))
    rw [zero,mul_zero]
  rw [original_allowed_block_transpose_mass_eq_tap]
  change (∑ i : Fin 18,w i*v i)=_
  calc
    _=∑ i∈U,w i*v i := (Finset.sum_subset (Finset.subset_univ U) outside).symm
    _=_ := by
      change (∑ i∈({s,r,q,p} : Finset (Fin 18)),w i*v i)=_
      rw [Finset.sum_insert (by decide : s∉({r,q,p}:Finset (Fin 18))),
        Finset.sum_insert (by decide : r∉({q,p}:Finset (Fin 18))),
        Finset.sum_pair (by decide : q≠p)]
      change w s*v s+(w r*v r+(w q*v q+w p*v p))=v s*w s+v r*w r+v q*w q+v p*w p
      ring

theorem original_raw_eight_third_old_normalized_transpose_mass
    (strict : ∀ i j,i≤j → A i j=0) {x : K}
    (early : ∀ i∈originalAllowedClockPool A b x,(12:ℕ) ≤ i.val)
    (s0 : b literalRawEightFifthLast18*reflectedClock A literalRawEightFifthLast18≠0)
    (r0 : b literalRawEightFourthLast18*reflectedClock A literalRawEightFourthLast18≠0)
    (q0 : b literalRawEightThirdLast18*reflectedClock A literalRawEightThirdLast18≠0)
    (p0 : b penultimate18*reflectedClock A penultimate18≠0)
    (w : Fin 18→K) (terminal : w (Fin.last 17)=0) :
    originalAllowedBlockMass A b x (mat A.transpose w)/originalAllowedBlockMass A b x b=
      rawEightNormalizedBlockTap A b x literalRawEightFifthLast18*
        rawEightNormalizedTailRow A b w literalRawEightFifthLast18+
      rawEightNormalizedBlockTap A b x literalRawEightFourthLast18*
        rawEightNormalizedTailRow A b w literalRawEightFourthLast18+
      rawEightNormalizedBlockTap A b x literalRawEightThirdLast18*
        rawEightNormalizedTailRow A b w literalRawEightThirdLast18+
      rawEightNormalizedBlockTap A b x penultimate18*rawEightNormalizedTailRow A b w penultimate18 := by
  rw [original_raw_eight_third_old_transpose_mass strict early w terminal]
  unfold rawEightNormalizedBlockTap rawEightNormalizedTailRow
  rw [original_raw_eight_paid_ratio_factor _ _ _ _ s0,original_raw_eight_paid_ratio_factor _ _ _ _ r0,
    original_raw_eight_paid_ratio_factor _ _ _ _ q0,original_raw_eight_paid_ratio_factor _ _ _ _ p0]
  simp only [add_div]

theorem original_raw_eight_third_old_normalized_seed_mass
    (strict : ∀ i j,i≤j → A i j=0) {x : K}
    (early : ∀ i∈originalAllowedClockPool A b x,(12:ℕ) ≤ i.val)
    (B0 : originalAllowedBlockMass A b x b≠0)
    (terminal : reflectedClock A (Fin.last 17)=0) (k : ℕ) :
    originalAllowedBlockMass A b x (reflectedStageRow A b (k+1))/originalAllowedBlockMass A b x b=
      ((k+2:ℕ):K)*
        (rawEightNormalizedBlockTap A b x literalRawEightFifthLast18*
            (reflectedClock A literalRawEightFifthLast18)^k+
          rawEightNormalizedBlockTap A b x literalRawEightFourthLast18*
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
  rw [form,original_allowed_block_mass_sub,third_old_block_mass_smul,
    original_allowed_block_weighted_power_exact,
    original_raw_eight_third_old_transpose_mass strict early w endW]
  unfold rawEightNormalizedBlockTap
  simp only [w,pow_succ]
  field_simp [B0]

#print axioms original_raw_eight_third_old_transpose_mass
#print axioms original_raw_eight_third_old_normalized_transpose_mass
#print axioms original_raw_eight_third_old_normalized_seed_mass

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
