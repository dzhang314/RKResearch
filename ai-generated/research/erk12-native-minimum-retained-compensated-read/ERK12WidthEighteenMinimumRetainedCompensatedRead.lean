module

public import ERK12WidthEighteenMinimumRetainedPaidTrace
public import ERK12LocalizedReciprocalCalibration

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # A compensated nonunit covector cannot occur in the actual retained minimum suffix -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse ERK11PaidPrefix ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix Classical BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

omit [CharZero K] in
private theorem supported_zero_or_clock_polynomial_moment {s : ℕ}
    (b y v : Fin s → K) {a : K} (nz : a ≠ 0)
    (localized : ∀ i, v i ≠ 0 → y i = 0 ∨ y i = a) (k : ℕ) (pos : k ≠ 0) :
    clockMoment b y v k = clockCharge b y v a * a^k := by
  simp only [clockMoment,clockCharge,row_apply,dotProduct,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases v0 : v i = 0
  · simp [v0,clockPart]
  · rcases localized i v0 with y0 | ya
    · simp [clockPart,y0,zero_pow pos,nz.symm]
    · simp [clockPart,ya]
      ring

/-- A paid grade-six vector confined to one nonzero reflected
abscissa and the unit abscissa has zero pooled ordinary mass at
the nonunit clock, provided it lives on the six retained positions.
A terminal correction is allowed and pays no positive clock mark. -/
theorem actual_minimum_retained_compensated_nonunit_read_zero
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 12 A b)
    {t : Fin 18} (P : MinimumProtectedAligned A b t)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut)
    {v : Fin 18 → K} (grade : v ∈ treeSpace A 6)
    (support : ∀ i ∉ retainedAtOrAfter Q.kept cut, v i = 0)
    {a : K} (nz : a ≠ 0)
    (localized : ∀ i, v i ≠ 0 → reflectedClock A i = 0 ∨ reflectedClock A i = a) :
    clockCharge b (reflectedClock A) v a = 0 := by
  by_contra mass
  let e := sharpSixEmbed C
  let M := physicalSliceMatrix e Q.reduced
  let Y := reflectedClock A
  let y := readPhysical e Y
  let h := readPhysical e (quadraticSeed A b)
  let b' := readPhysical e b
  let u := readPhysical e v
  let m := clockCharge b Y v a
  have exactTrace : ProtectedSixPaidTrace M b' y h u ∧ ∀ k,tap M b' k u = tap A b k v :=
    actual_minimum_retained_six_paid_trace strict ho P Q C grade support
  obtain ⟨trace,agree⟩ := exactTrace
  have model (k : ℕ) (pos : 0 < k) (pay : k ≤ 5) :
      tap M b' k u = m*a^k/(k.factorial:K) := by
    rw [agree]
    have r := native_clockMoment (q:=k) ho grade (by omega)
    rw [supported_zero_or_clock_polynomial_moment b Y v nz localized k (by omega)] at r
    apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).mpr
    simpa only [m,mul_comm] using r.symm
  have t2 := model 2 (by decide) (by decide)
  have t3 := model 3 (by decide) (by decide)
  have t4 := model 4 (by decide) (by decide)
  have t5 := model 5 (by decide) (by decide)
  change tap M b' 2 u=m*a^2/(2:K) at t2
  change tap M b' 3 u=m*a^3/(6:K) at t3
  change tap M b' 4 u=m*a^4/(24:K) at t4
  change tap M b' 5 u=m*a^5/(120:K) at t5
  have live : tap M b' 5 u ≠ 0 := by
    rw [t5]
    exact div_ne_zero (mul_ne_zero mass (pow_ne_zero _ nz)) (by norm_num)
  obtain ⟨r2,r3⟩ := localized_five_reciprocal_exact mass nz t2 t3 t4 t5
  rcases raw_protected_five_reciprocal_either_zero trace.strict live trace.penH trace.endH
    trace.clock trace.comm trace.hEarly trace.hComm with zero | zero
  · rw [r2] at zero
    exact (div_ne_zero (by norm_num) (pow_ne_zero _ nz)) zero
  · rw [r3] at zero
    exact (div_ne_zero (by norm_num) (pow_ne_zero _ nz)) zero

#print axioms actual_minimum_retained_compensated_nonunit_read_zero

end

end RKResearch.Certified.Graded.ERK12.WidthEighteen
