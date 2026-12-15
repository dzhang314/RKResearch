module

public import RKCert.ReviewedNative.Chronological.RationalPencilDegree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Lean.Elab.Tactic.Omega

public section

/-! # Translation differences reduce rational growth -/

namespace RKResearch.Certified.Graded.Chronological

open Polynomial

variable {K : Type*} [Field K]

/-- A nonzero translated difference loses at least one degree at
infinity. This includes rational functions of negative degree. -/
theorem parameterShift_sub_intDegree_lt (a : K) (f : RatFunc K)
    (nz : parameterShift a f - f ≠ 0) :
    (parameterShift a f - f).intDegree < f.intDegree := by
  have f0 : f ≠ 0 := by
    intro eq
    simp [eq] at nz
  let p := f.num
  let q := f.denom
  let τ : Polynomial K := X + C a
  let P := p.comp τ
  let Q := q.comp τ
  let A := algebraMap (Polynomial K) (RatFunc K)
  have p0 : p ≠ 0 := RatFunc.num_ne_zero f0
  have q0 : q ≠ 0 := f.denom_ne_zero
  have τdegree : τ.natDegree = 1 := Polynomial.natDegree_X_add_C a
  have τmonic : τ.Monic := Polynomial.monic_X_add_C a
  have compDegree (h : Polynomial K) : (h.comp τ).natDegree = h.natDegree := by
    rw [Polynomial.natDegree_comp, τdegree, mul_one]
  have compLeading (h : Polynomial K) : (h.comp τ).leadingCoeff = h.leadingCoeff := by
    rw [Polynomial.leadingCoeff_comp (by simp [τdegree]), τmonic.leadingCoeff, one_pow, mul_one]
  have compNZ (h : Polynomial K) (n : h ≠ 0) : h.comp τ ≠ 0 := by
    rw [← Polynomial.leadingCoeff_ne_zero, compLeading, Polynomial.leadingCoeff_ne_zero]
    exact n
  have P0 : P ≠ 0 := compNZ p p0
  have Q0 : Q ≠ 0 := compNZ q q0
  have frac : f = A p / A q := (RatFunc.num_div_denom f).symm
  have shifted : parameterShift a f = A P / A Q := by
    rw [frac, map_div₀, parameterShift_polynomial, parameterShift_polynomial]
  have diff : parameterShift a f - f = A (P*q-p*Q) / A (Q*q) := by
    rw [shifted, frac, div_sub_div _ _ (RatFunc.algebraMap_ne_zero Q0) (RatFunc.algebraMap_ne_zero q0)]
    simp only [map_mul, map_sub]
    change (A P * A q - A Q * A p) / (A Q * A q) = _
    rw [mul_comm (A Q) (A p)]
  have n0 : P*q-p*Q ≠ 0 := by
    intro eq
    simp [diff, eq, A] at nz
  have dp : (P*q).natDegree = p.natDegree + q.natDegree := by
    rw [Polynomial.natDegree_mul P0 q0, compDegree]
  have dq : (p*Q).natDegree = p.natDegree + q.natDegree := by
    rw [Polynomial.natDegree_mul p0 Q0, compDegree]
  have leading : (P*q).leadingCoeff = (p*Q).leadingCoeff := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, compLeading, compLeading]
  have eqdeg : (P*q).degree = (p*Q).degree := by
    rw [Polynomial.degree_eq_natDegree (mul_ne_zero P0 q0),
      Polynomial.degree_eq_natDegree (mul_ne_zero p0 Q0), dp, dq]
  have drop : (P*q-p*Q).natDegree < p.natDegree + q.natDegree := by
    apply (Polynomial.natDegree_lt_iff_degree_lt n0).mpr
    rw [← dp, ← Polynomial.degree_eq_natDegree (mul_ne_zero P0 q0)]
    exact Polynomial.degree_sub_lt_left eqdeg (mul_ne_zero P0 q0) leading
  change _ < (p.natDegree : ℤ) - q.natDegree
  rw [diff, RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero n0)
    (RatFunc.algebraMap_ne_zero (mul_ne_zero Q0 q0)),
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial,
    Polynomial.natDegree_mul Q0 q0, compDegree]
  omega

private theorem degree_add_of_strict {x y : RatFunc K} (x0 : x ≠ 0) (y0 : y ≠ 0)
    (lt : x.intDegree < y.intDegree) :
    x+y ≠ 0 ∧ (x+y).intDegree = y.intDegree := by
  have nz : x+y ≠ 0 := by
    intro h
    have eq : x = -y := eq_neg_of_add_eq_zero_left h
    rw [eq, RatFunc.intDegree_neg] at lt
    exact (lt_irrefl _ lt)
  refine ⟨nz, le_antisymm ?_ ?_⟩
  · have bound : (x+y).intDegree ≤ max x.intDegree y.intDegree := by
      solve_by_elim only [RatFunc.intDegree_add_le, y0, nz]
    simpa only [max_eq_right lt.le] using bound
  · have cancel : (x+y) + -x = y := by rw [add_comm x y, add_assoc, add_neg_cancel, add_zero]
    have minus : -x ≠ 0 := neg_ne_zero.mpr x0
    have cancel0 : (x+y) + -x ≠ 0 := by rwa [cancel]
    have bound : ((x+y) + -x).intDegree ≤ max (x+y).intDegree (-x).intDegree := by
      solve_by_elim only [RatFunc.intDegree_add_le, minus, cancel0]
    rw [cancel, RatFunc.intDegree_neg] at bound
    exact (le_max_iff.mp bound).resolve_right (not_le.mpr lt)

/-- A factor attached to a different clock preserves the degree and
nonvanishing of the current scalar multiplier. -/
theorem parameterShift_distinct_clock_factor (a ξ η : K) (distinct : ξ ≠ η)
    (f : RatFunc K) (f0 : f ≠ 0) :
    let z := RatFunc.C ξ * parameterShift a f - RatFunc.C η * f
    z ≠ 0 ∧ z.intDegree = f.intDegree := by
  let lo := RatFunc.C ξ * (parameterShift a f - f)
  let hi := RatFunc.C (ξ-η) * f
  have hiC : RatFunc.C (ξ-η) ≠ 0 := by
    simpa only [map_zero] using (RatFunc.C_injective (K := K)).ne (sub_ne_zero.mpr distinct)
  have hi0 : hi ≠ 0 := mul_ne_zero hiC f0
  have dh : hi.intDegree = f.intDegree := by
    dsimp only [hi]
    rw [RatFunc.intDegree_mul hiC f0, RatFunc.intDegree_C, zero_add]
  have sum : RatFunc.C ξ * parameterShift a f - RatFunc.C η * f = lo + hi := by
    simp only [lo, hi, map_sub, mul_sub, sub_mul]
    exact (sub_add_sub_cancel _ _ _).symm
  dsimp only
  rw [sum]
  by_cases lo0 : lo = 0
  · simpa only [lo0, zero_add] using And.intro hi0 dh
  have c0 : RatFunc.C ξ ≠ 0 := by
    intro eq
    simp [lo, eq] at lo0
  have d0 : parameterShift a f-f ≠ 0 := by
    intro eq
    simp [lo, eq] at lo0
  have dl : lo.intDegree < hi.intDegree := by
    rw [dh]
    change (RatFunc.C ξ * (parameterShift a f-f)).intDegree < _
    rw [RatFunc.intDegree_mul c0 d0, RatFunc.intDegree_C, zero_add]
    exact parameterShift_sub_intDegree_lt a f d0
  exact (degree_add_of_strict lo0 hi0 dl).imp_right (fun h => h.trans dh)

end RKResearch.Certified.Graded.Chronological
