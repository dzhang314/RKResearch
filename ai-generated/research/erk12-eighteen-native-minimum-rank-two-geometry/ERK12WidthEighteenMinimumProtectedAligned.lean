module
public import ERK12WidthEighteenMinimumAlignedDelayed
public import ERK12WidthEighteenUnmarkedBetaPrefix
public import ERK12BetaOneWideExit
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module WeightedNative RKCert.Endpoint.WeightedClock
open scoped Matrix

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The native five-mark weighted prefix exclusion proves the
actual penultimate tap for any original aligned tableau with
enough h labels. No general weighted-order-eleven floor is used. -/
theorem actual_aligned_five_mark_beta_penultimate_nonzero
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (first : firstSeed A b=0)
    (many : 5≤(weightedSites (reflectedClock A) (quadraticSeed A b)).card) :
    mat A.transpose b penultimate18≠0 := by
  intro silent
  let β := mat A.transpose b
  have tail (i : Fin 18) (hi : (16:ℕ)≤(i:ℕ)) : β i=0 := by
    by_cases last : i=Fin.last 17
    · rw [last]
      exact mat_transpose_last strict b
    · have notLast : i.val≠17 := fun e=>last (Fin.ext e)
      have e : i=penultimate18 := by
        apply Fin.ext
        change (i:ℕ)=16
        have := i.isLt
        omega
      rw [e]
      exact silent
  have full := actual_beta_first_seed_eq_h (mat_transpose_b_eq_reflected first)
  have seed : betaSeed (betaPrefixMatrix A) (betaPrefixWeight A b) 1 0 =
      quadraticSeed A b ∘ Fin.castLE betaPrefixLength := by
    rw [betaPrefixMatrix,betaPrefixWeight,beta_seed_prefix_of_suffix_zero strict betaPrefixLength tail,full]
  have hTail (i : Fin 18) (hi : (16:ℕ)≤(i:ℕ)) : quadraticSeed A b i=0 := by
    rw [←full]
    exact beta_seed_zero_on_cut_suffix strict tail 1 0 i hi
  have n : 5≤(weightedSites (reflectedClock (betaPrefixMatrix A))
      (betaSeed (betaPrefixMatrix A) (betaPrefixWeight A b) 1 0)).card := by
    rw [seed,beta_weightedSites_prefix_eq strict betaPrefixLength _ hTail]
    exact many
  exact beta_one_at_least_five_labels_false
    (prefix_strict_lower strict betaPrefixLength)
    (actual_beta_prefix_of_penultimate_zero strict ho silent) (by decide) n

theorem minimum_delayed_record_first_seed_zero {t : Fin 18}
    (D : MinimumAlignedDelayed A b t) : firstSeed A b=0 := by
  by_contra nonzero
  have rank := first_dim_one nonzero
  rw [D.hBand 0 (by decide),weightedBand_rank _ _ 0 (Nat.zero_le _)] at rank
  omega

/-- The actual rank-six delayed branch has its stated literal two
final physical rows, not just some two slots of a reduced bank. -/
structure MinimumProtectedAligned (A : Matrix (Fin 18) (Fin 18) K)
    (b : Fin 18→K) (t : Fin 18) : Prop where
  lastPhysical : t=Fin.last 17
  alignment : mat A.transpose b=diag (reflectedClock A) b
  lastLive : b (Fin.last 17)≠0
  terminal : reflectedClock A (Fin.last 17)=0
  betaPen : mat A.transpose b penultimate18≠0
  penLive : b penultimate18≠0
  penOffUnit : reflectedClock A penultimate18≠0
  penH : quadraticSeed A b penultimate18=-(b penultimate18*(reflectedClock A penultimate18)^2)
  penHLive : quadraticSeed A b penultimate18≠0
  terminalH : quadraticSeed A b (Fin.last 17)=0

theorem actual_minimum_protected_aligned
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t) :
    MinimumProtectedAligned A b t := by
  have first := minimum_delayed_record_first_seed_zero D
  have align := mat_transpose_b_eq_reflected first
  have pen := actual_aligned_five_mark_beta_penultimate_nonzero strict ho first D.hSites
  have tap : A (Fin.last 17) penultimate18 * b (Fin.last 17)≠0 := by
    rw [←mat_transpose_penultimate strict]
    exact pen
  have bLast := (mul_ne_zero_iff.mp tap).2
  have tlast : t=Fin.last 17 := le_antisymm (Fin.le_last t)
    (not_lt.mp (fun later=>bLast (last.after _ later)))
  have yLast : reflectedClock A (Fin.last 17)=0 := by
    change 1-nodes A (Fin.last 17)=0
    rw [←tlast,D.terminalUnit,sub_self]
  have pb : reflectedClock A penultimate18*b penultimate18≠0 := by
    rw [←diag_apply,←align]
    exact pen
  have byp := (mul_ne_zero_iff.mp pb).1
  have bpen := (mul_ne_zero_iff.mp pb).2
  have penH : quadraticSeed A b penultimate18 =
      -(b penultimate18*(reflectedClock A penultimate18)^2) := by
    rw [quadratic_seed_literal]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mat_transpose_penultimate strict,diag_apply,
      yLast,zero_mul,mul_zero,zero_sub]
    ring
  refine ⟨tlast,align,bLast,yLast,pen,bpen,byp,penH,?_,?_⟩
  · rw [penH,neg_ne_zero]
    exact mul_ne_zero bpen (pow_ne_zero _ byp)
  · rw [←tlast]
    exact D.hTerminalZero

#print axioms actual_aligned_five_mark_beta_penultimate_nonzero
#print axioms actual_minimum_protected_aligned

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
