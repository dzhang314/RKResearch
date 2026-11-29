module

public import RKCert.ReviewedNative.DIRK11RealContactIVT
public import RKCert.ReviewedNative.DIRK11RealRootSelection
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact interval roots for the initial three degree-at-most-four
source equations, using algebraic divided differences. -/
namespace RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace

open Set Polynomial
open scoped Polynomial

private theorem scale_positive : (0:ℝ)<(scale:ℝ) := by norm_num [scale]

noncomputable def Box.lowerPoint (b : Box) : ℝ := (b.lo:ℝ)/(scale:ℝ)
noncomputable def Box.upperPoint (b : Box) : ℝ := (b.hi:ℝ)/(scale:ℝ)

theorem Box.covers_iff (b : Box) (x : ℝ) :
    b.covers x ↔ x∈Icc b.lowerPoint b.upperPoint := by
  rw [mem_Icc]
  exact and_congr (div_le_iff₀ scale_positive).symm (by
    change x*(scale:ℝ) ≤ (b.hi:ℝ) ↔ x≤(b.hi:ℝ)/(scale:ℝ)
    exact (le_div_iff₀ scale_positive).symm)

theorem Box.lower_covers (b : Box) (h : b.lo≤b.hi) : b.covers b.lowerPoint := by
  have e : (b.lo:ℝ)≤(b.hi:ℝ) := by exact_mod_cast h
  exact (b.covers_iff _).2 ⟨le_rfl,div_le_div_of_nonneg_right e scale_positive.le⟩

theorem Box.upper_covers (b : Box) (h : b.lo≤b.hi) : b.covers b.upperPoint := by
  have e : (b.lo:ℝ)≤(b.hi:ℝ) := by exact_mod_cast h
  exact (b.covers_iff _).2 ⟨div_le_div_of_nonneg_right e scale_positive.le,le_rfl⟩

noncomputable def quartic (a b c d e : ℝ) : ℝ[X] :=
  C a+C b*X+C c*X^2+C d*X^3+C e*X^4

theorem quartic_eval (a b c d e x : ℝ) :
    (quartic a b c d e).eval x=a+b*x+c*x^2+d*x^3+e*x^4 := by simp [quartic]

noncomputable def dividedDifference (b c d e x y : ℝ) : ℝ :=
  b+c*(x+y)+d*(x^2+x*y+y^2)+e*(x^3+x^2*y+x*y^2+y^3)

theorem quartic_difference (a b c d e x y : ℝ) :
    (quartic a b c d e).eval x-(quartic a b c d e).eval y =
      (x-y)*dividedDifference b c d e x y := by
  rw [quartic_eval,quartic_eval]
  unfold dividedDifference
  ring

/-- Strict endpoint signs and a live divided difference on the
entire certified box give a unique real root in that fixed box. -/
theorem quartic_root_in_box (a b c d e : ℝ) (B : Box) (proper : B.lo<B.hi)
    (ends : (quartic a b c d e).eval B.lowerPoint * (quartic a b c d e).eval B.upperPoint<0)
    (live : ∀ x y, B.covers x → B.covers y → dividedDifference b c d e x y≠0) :
    ∃! x : Icc B.lowerPoint B.upperPoint, (quartic a b c d e).eval (x:ℝ)=0 := by
  let P := quartic a b c d e
  have hi : B.lowerPoint<B.upperPoint := by
    apply div_lt_div_of_pos_right _ scale_positive
    exact_mod_cast proper
  let f : Unit → ℝ → ℝ := fun _ x => P.eval x
  have co : Continuous (fun v : Unit × Icc B.lowerPoint B.upperPoint => f v.1 v.2) :=
    P.continuous.comp (continuous_subtype_val.comp continuous_snd)
  apply Branch.unique_in_bracket B.lowerPoint B.upperPoint hi f co (fun _ => ends) ?_ ()
  intro i x y hx hy ex ey
  have h := quartic_difference a b c d e x y
  change (quartic a b c d e).eval x=0 at ex
  change (quartic a b c d e).eval y=0 at ey
  rw [ex,ey,sub_self] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right
    (live x y ((B.covers_iff _).2 hx) ((B.covers_iff _).2 hy)))

end RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace

#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.quartic_root_in_box
