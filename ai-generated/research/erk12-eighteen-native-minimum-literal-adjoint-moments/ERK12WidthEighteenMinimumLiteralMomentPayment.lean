module
public import ERK12WidthEighteenMinimumLiteralAdjoints
public import ERK12WidthEighteenNewtonMomentPayment

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial ERK11PaidPrefix ERK11BudgetFive ERK12.ProtectedPools RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix BigOperators
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→ K}

theorem actual_minimum_marked_h_back {t : Fin 18}
    (D : MinimumAlignedDelayed A b t) (k : ℕ) (small : k≤ 3) :
    reflectedHMark A b k∈back A b (k+1) := by
  rw [D.hBand (k+1) (by omega)]
  apply mem_weightedBand.mpr
  refine ⟨X^k,(degree_X_pow_le k).trans_lt (by exact_mod_cast Nat.lt_succ_self k),?_⟩
  funext i
  rw [weightedEval_apply,eval_pow,eval_X,reflectedHMark_at]

/-- The original h moment is paid directly by the measured flag
at grade nine, including a possible active h atom at clock zero. -/
theorem actual_minimum_original_hY_moment (ho : HasOrder 12 A b) {t : Fin 18}
    (D : MinimumAlignedDelayed A b t) :
    ∑ i,reflectedClock A i*quadraticSeed A b i=0 := by
  have read := mem_annih.mp (back_annih ho 0 2 (by decide)
    (actual_minimum_marked_h_back D 1 (by decide))) _ (one_mem_treeSpace A 0)
  rw [row_apply,dotProduct] at read
  simpa only [reflectedHMark_at,pow_one,Pi.one_apply,mul_one] using read

theorem actual_original_reflected_power_sum_nonzero (ho : HasOrder 12 A b)
    (k : ℕ) (ok : k+1≤ 12) :
    (∑ i,(reflectedClock A i)^k*b i)≠0 := by
  intro zero
  have pay := reflected_power_mass ho k ok
  have eq : reflectedProbe A b 0 k 1=∑ i,(reflectedClock A i)^k*b i := by
    simp only [reflectedProbe,row_apply,dotProduct,Pi.one_apply,mul_one,pow_zero,one_mul,mul_comm]
  rw [eq,zero,mul_zero] at pay
  exact one_ne_zero pay.symm

theorem actual_minimum_literal_cyclic_moment
    (strict : ∀ i k,i≤ k → A i k=0)
    {v : Fin 18→ K} (late : LateAt 12 v) (ell : Fin 18→ K) (j k : ℕ) :
    clockMoment (minTail ell) (minTailY A) (η (minTailMatrix A) (minTail v) j) k
      = clockMoment ell (reflectedClock A) (η A v j) k := by
  rw [←row_clockWeightedPower_equals_moment,←row_clockWeightedPower_equals_moment]
  change tap (minTailMatrix A) (minTail (clockWeightedPower ell (reflectedClock A) k)) j (minTail v)
    = tap A (clockWeightedPower ell (reflectedClock A) k) j v
  exact literal_six_raw_tap strict late j

/-- Paid Newton cyclic tests on the literal last six: no
reconstruction of order or even of the clocks on a small tableau. -/
theorem actual_minimum_literal_newton_moments
    (strict : ∀ i k,i≤ k → A i k=0) (ho : HasOrder 12 A b)
    {t : Fin 18} (D : MinimumAlignedDelayed A b t)
    {v : Fin 18→ K} (grade : v∈treeSpace A 6) (late : LateAt 12 v) :
    let M := minTailMatrix A
    let g := minTailH A b
    let w := minTail b
    let y := minTailY A
    let x := minTail v
    (∀ j k,j+k< 4 → clockMoment g y (η M x j) k=0) ∧
    (∀ j k,j+k< 4 → clockMoment w y (η M x j) (k+2)=
      ((k+2:ℕ):K)*clockMoment w y (η M x (j+1)) (k+1)) := by
  dsimp only
  constructor
  · intro j k paid
    rw [actual_minimum_literal_cyclic_moment strict late (quadraticSeed A b) j k,←sharp_h_mark_eq_clockMoment]
    have mark := actual_minimum_marked_h_back D k (by omega)
    exact mem_annih.mp (back_annih ho (6+j) (k+1) (by omega) mark) _ (pow_mem_tree 6 j grade)
  · intro j k paid
    rw [actual_minimum_literal_cyclic_moment strict late b j (k+2),
      actual_minimum_literal_cyclic_moment strict late b (j+1) (k+1),
      native_clockMoment ho (pow_mem_tree 6 j grade) (by omega),
      native_clockMoment ho (pow_mem_tree 6 (j+1) grade) (by omega),
      tap_then_pow,tap_then_pow,show k+1+(j+1)=k+2+j by omega,
      Nat.factorial_succ (k+1),Nat.cast_mul,mul_assoc]

#print axioms actual_minimum_original_hY_moment
#print axioms actual_original_reflected_power_sum_nonzero
#print axioms actual_minimum_literal_newton_moments

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
