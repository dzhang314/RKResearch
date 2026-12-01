module
public import ERK12WidthEighteenMinimumLiteralNewtonTop
public import ERK12WidthEighteenMinimumLiteralTailSeed
public import ERK12WidthEighteenDistinctNewtonExit

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint ERK11PaidPrefix ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix BigOperators
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→ K}

private theorem min_linear_correction_degree (a : K) {P L : K[X]}
    (p : P.degree< (2:WithBot ℕ)) (l : L.degree< (3:WithBot ℕ)) :
    (linearShadowCorrection a P L).degree< (3:WithBot ℕ) := by
  apply (degree_sub_le _ _).trans_lt
  apply max_lt_iff.mpr
  constructor
  · apply (degree_add_le _ _).trans_lt
    exact max_lt_iff.mpr ⟨(degree_smul_le _ _).trans_lt l,
      (degree_smul_le _ _).trans_lt (p.trans (by decide))⟩
  · exact (degree_X_pow_le 2).trans_lt (by decide)

/-- In the actual aligned, growing visible minimum chart the
literal last five nonterminal clocks cannot all be h-active and
distinct. The original E6 supplies the exterior seed. The budget
five fourth tap vanishes while its fifth tap is visible. The
third tap and then the linear shadow correction are forced zero,
contradicting the original ordinary reflected moments. -/
theorem actual_minimum_literal_distinct_active_false
    (strict : ∀ i j,i≤ j→ A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (D : MinimumAlignedDelayed A b t) (P : MinimumProtectedAligned A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (G : MinimumLiteralLateGeometry A b) :
    False := by
  let M := minTailMatrix A
  let Y := reflectedClock A
  let H := quadraticSeed A b
  let y := minTailY A
  let h := minTailH A b
  let w := minTail b
  let a := Y penultimate18
  obtain ⟨v,grade,late,seen⟩ := actual_minimum_literal_six_has_exterior_seed strict ho f6 P F
  have top := actual_minimum_literal_newton_top strict ho D P G grade late seen
  have four := actual_penultimate_zero_on_literal_six (n:=12) strict ho
    (by decide : 6+6≤ 12) P.lastLive grade late
  obtain ⟨d₄,d₃⟩ := native_budget_five_geometric (n:=12) strict ho (by decide)
    (by decide : 6+6≤ 12) grade late top
  have ratio : topRatio A b v 5=0 := (mul_eq_zero.mp (d₄.symm.trans four)).resolve_right top
  have three : tap A b 3 v=0 := by rw [d₃,ratio,zero_pow (by decide : 2≠0),zero_mul]
  have lift (j : ℕ) : tap M w j (minTail v)=tap A b j v := literal_six_raw_tap strict late j
  have moments := (actual_minimum_literal_newton_moments strict ho D grade late).1
  have hEarly (j : ℕ) (paid : j≤ 3) : row h (η M (minTail v) j)=0 := by
    have exactPay := moments j 0 (by omega)
    simpa only [clockMoment,pow_zero,one_mul] using exactPay
  have s := raw_distinct_three_donor_shadow_zero (A:=M) (b:=w) (y:=y) (h:=h) (v:=minTail v)
    (literal_six_matrix_strict strict) (by rwa [lift]) (by rwa [lift]) (by rwa [lift])
    P.terminalH P.terminal P.penH (actual_minimum_literal_b_alignment strict P) hEarly
  have aEq : y 4=a := rfl
  rw [aEq] at s
  obtain ⟨Q,dQ,_,qOld,qNew⟩ := actual_minimum_literal_b_adjoints strict D P 2 (by decide) (by decide)
  obtain ⟨L,dL,_,lOld,lNew⟩ := actual_minimum_literal_h_adjoints strict D P 1 (by decide)
  let R := linearShadowCorrection a Q L
  have dR : R.degree< (3:WithBot ℕ) := min_linear_correction_degree a dQ dL
  have tail := linear_shadow_correction_eq (A:=M) (b:=w) (y:=y) (h:=h) a qNew lNew
  have original := linear_shadow_correction_eq (A:=A) (b:=b) (y:=Y) (h:=H) a qOld lOld
  have active (i : Fin 6) (hi : i.val< 5) : h i≠0 := min_tail_late_active G hi
  have different (i j : Fin 6) (hi : i.val< 5) (hj : j.val< 5) (eq : y i=y j) : i=j :=
    min_tail_late_clocks_distinct G hi hj eq
  have zero := raw_retained_linear_shadow_correction_zero (literal_six_matrix_strict strict)
    active different s R dR tail
  change (3:K)•mat A.transpose (diag Y (linearNewtonShadow b Y H a))=
    diag Y (diag Y (linearNewtonShadow b Y H a))+clockWeightedPolynomial H Y R at original
  rw [zero] at original
  have clear : clockWeightedPolynomial H Y (0:K[X])=0 := by
    ext i
    simp only [clockWeightedPolynomial,clockWeightedRow,eval_zero,zero_mul,Pi.zero_apply]
  rw [clear,add_zero] at original
  exact original_linear_shadow_exclusion strict b Y H a P.penOffUnit original
    (actual_minimum_original_hY_moment ho D)
    (actual_original_reflected_power_sum_nonzero ho 2 (by decide))

#print axioms actual_minimum_literal_distinct_active_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
