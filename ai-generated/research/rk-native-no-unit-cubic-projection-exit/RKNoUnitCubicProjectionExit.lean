module

public import RKNoUnitCubicProjectionSemantics
public import RKNoUnitCubicSpecialX
public import RKNoUnitCubicNormCarryExit

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Both exact norm deflations exclude the remaining cubic slope -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.NoUnitCubic
open RKResearch.Certified.Arithmetic.IntegerTape
open RKResearch.Certified.Arithmetic.Quartic

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private theorem deflated_root_2 {x v : K}
    (ex : evaluate x exceptionallyZeroX≠0)
    (f : monicValue v (evaluate x ∘ monicTape)=0)
    (g : value v (evaluate x ∘ gExact2)=0) : evaluate x deflatedNorm2=0 := by
  have z := quartic_norm_zero_of_common_root f g
  rw [←map_quartic_norm (tape_evaluation_preserves x) monicTape gExact2] at z
  have e := congrArg (evaluate x) norm_tape_deflated_2
  simp only [evaluate_trim,evaluate_scale,evaluate_mul] at e
  rw [z] at e
  have content : (normContent2:K)≠0 := Int.cast_ne_zero.mpr (by unfold normContent2; decide)
  have nonzero := mul_ne_zero ex (mul_ne_zero ex ex)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left content)).resolve_left nonzero

private theorem deflated_root_3 {x v : K}
    (ex : evaluate x exceptionallyZeroX≠0)
    (f : monicValue v (evaluate x ∘ monicTape)=0)
    (g : value v (evaluate x ∘ gExact3)=0) : evaluate x deflatedNorm3=0 := by
  have z := quartic_norm_zero_of_common_root f g
  rw [←map_quartic_norm (tape_evaluation_preserves x) monicTape gExact3] at z
  have e := congrArg (evaluate x) norm_tape_deflated_3
  simp only [evaluate_trim,evaluate_scale,evaluate_mul] at e
  rw [z] at e
  have content : (normContent3:K)≠0 := Int.cast_ne_zero.mpr (by unfold normContent3; decide)
  have nonzero := mul_ne_zero ex (mul_ne_zero ex ex)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left content)).resolve_left nonzero

private theorem no_deflated_pair {x : K}
    (one : evaluate x deflatedNorm2=0) (two : evaluate x deflatedNorm3=0) : False :=
  BezoutCarries.no_common_evaluation one two

/-- The nonzero-parameter-slope cubic projection is impossible
over a characteristic-zero field. Every arithmetic relation is
checked as an actual integer coefficient identity. -/
theorem nonzero_slope_cubic_hankel_false {x y u : K}
    (slope : twoEndedBackSlope x y≠0)
    (fit : twoEndedBackSlope x y*u=twoEndedBackNumerator x y)
    (qroot : twoEndedBackQuartic x y=0)
    (h2 : twoEndedHankelMinor (twoEndedHankelMoment (twoEndedForwardCubic x u) x y) 2=0)
    (h3 : twoEndedHankelMinor (twoEndedHankelMoment (twoEndedForwardCubic x u) x y) 3=0) : False := by
  have f : monicValue (5*y) (evaluate x ∘ monicTape)=0 := by
    rw [monic_tape_value,qroot,mul_zero]
  have g2 := g_exact_2_value_zero fit qroot h2
  have g3 := g_exact_3_value_zero fit qroot h3
  by_cases ex : evaluate x exceptionallyZeroX=0
  · have e := exceptional_x_common_root_has_zero_slope ex f g2
    apply slope
    unfold twoEndedBackSlope
    linear_combination (14:K)*e
  · exact no_deflated_pair (deflated_root_2 ex f g2) (deflated_root_3 ex f g3)

#print axioms nonzero_slope_cubic_hankel_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen.NoUnitCubic
