module
public import ERK12WidthEighteenMinimumNewtonAdjoints
public import ERKNativeLiteralSixRawRead
public import ERK12WidthEighteenNewtonRowTransfer

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→ K}

abbrev minTail (v : Fin 18→ K) : Fin 6→ K := literalTailSix 12 v
abbrev minTailMatrix (A : Matrix (Fin 18) (Fin 18) K) :
    Matrix (Fin 6) (Fin 6) K := literalTailSixMatrix 12 A
abbrev minTailY (A : Matrix (Fin 18) (Fin 18) K) : Fin 6→ K := minTail (reflectedClock A)
abbrev minTailH (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→ K) : Fin 6→ K :=
  minTail (quadraticSeed A b)

/-- One original polynomial simultaneously controls the actual
ordinary adjoint and its literal suffix reading. No reduced
adjoint is re-derived from the last six alone. -/
theorem actual_minimum_literal_b_adjoints
    (strict : ∀ i k, i≤ k → A i k=0) {t : Fin 18}
    (D : MinimumAlignedDelayed A b t) (P : MinimumProtectedAligned A b t)
    (j : ℕ) (pos : 1≤ j) (paid : j≤ 4) :
    let Y := reflectedClock A
    let H := quadraticSeed A b
    ∃ Q : K[X],Q.degree< (j:WithBot ℕ) ∧ Q.eval (Y penultimate18)=(Y penultimate18)^(j-1) ∧
      ((j+1:ℕ):K) • mat A.transpose (clockWeightedPower b Y j)=
        clockWeightedPower b Y (j+1)+clockWeightedPolynomial H Y Q ∧
      ((j+1:ℕ):K) • mat (minTailMatrix A).transpose (clockWeightedPower (minTail b) (minTailY A) j)=
        clockWeightedPower (minTail b) (minTailY A) (j+1)
          +clockWeightedPolynomial (minTailH A b) (minTailY A) Q := by
  dsimp only
  obtain ⟨Q,deg,law,root⟩ := actual_minimum_delayed_newton_b_adjoints strict D P j pos paid
  have eq (k : ℕ) : reflectedStageWeight A b k=clockWeightedPower b (reflectedClock A) k := by
    funext i
    exact mul_comm _ _
  rw [eq j,eq (j+1),weightedEval_eq_clockWeightedPolynomial] at law
  refine ⟨Q,deg,root,law,?_⟩
  have slice := congrArg minTail law
  change ((j+1:ℕ):K)•minTail (mat A.transpose (clockWeightedPower b (reflectedClock A) j))=
    clockWeightedPower (minTail b) (minTailY A) (j+1)+clockWeightedPolynomial (minTailH A b) (minTailY A) Q at slice
  have tr : mat (minTailMatrix A).transpose (clockWeightedPower (minTail b) (minTailY A) j)=
      minTail (mat A.transpose (clockWeightedPower b (reflectedClock A) j)) :=
    literal_six_transpose_restrict strict (clockWeightedPower b (reflectedClock A) j)
  exact (congrArg (fun z : Fin 6→K => ((j+1:ℕ):K)•z) tr).trans slice

/-- The exact h-advance polynomials similarly restrict across the
literal final six, with their actual protected penultimate root. -/
theorem actual_minimum_literal_h_adjoints
    (strict : ∀ i k, i≤ k → A i k=0) {t : Fin 18}
    (D : MinimumAlignedDelayed A b t) (P : MinimumProtectedAligned A b t)
    (k : ℕ) (paid : k≤ 2) :
    let Y := reflectedClock A
    let H := quadraticSeed A b
    ∃ L : K[X],L.degree< ((k+2:ℕ):WithBot ℕ) ∧ L.eval (Y penultimate18)=0 ∧
      mat A.transpose (clockWeightedPower H Y k)=clockWeightedPolynomial H Y L ∧
      mat (minTailMatrix A).transpose (clockWeightedPower (minTailH A b) (minTailY A) k)=
        clockWeightedPolynomial (minTailH A b) (minTailY A) L := by
  dsimp only
  obtain ⟨L,deg,law,root⟩ := actual_minimum_delayed_newton_h_adjoints strict D P k paid
  have eq : reflectedHMark A b k=clockWeightedPower (quadraticSeed A b) (reflectedClock A) k := by
    funext i
    exact reflectedHMark_at i k
  rw [eq,weightedEval_eq_clockWeightedPolynomial] at law
  refine ⟨L,deg,root,law,?_⟩
  have slice := congrArg minTail law
  change minTail (mat A.transpose (clockWeightedPower (quadraticSeed A b) (reflectedClock A) k))=
    clockWeightedPolynomial (minTailH A b) (minTailY A) L at slice
  have tr : mat (minTailMatrix A).transpose (clockWeightedPower (minTailH A b) (minTailY A) k)=
      minTail (mat A.transpose (clockWeightedPower (quadraticSeed A b) (reflectedClock A) k)) :=
    literal_six_transpose_restrict strict (clockWeightedPower (quadraticSeed A b) (reflectedClock A) k)
  exact tr.trans slice

theorem actual_minimum_literal_quadratic_adjoint
    (strict : ∀ i k,i≤ k → A i k=0) {t : Fin 18}
    (D : MinimumAlignedDelayed A b t) (P : MinimumProtectedAligned A b t) :
    (2:K)•mat (minTailMatrix A).transpose (fun i=>minTailY A i*minTail b i)=
      (fun i=>(minTailY A i)^2*minTail b i)+minTailH A b := by
  obtain ⟨Q,deg,atPen,_,law⟩ := actual_minimum_literal_b_adjoints strict D P 1 (by decide) (by decide)
  let x := reflectedClock A penultimate18
  have one : Q=1 := by
    apply sub_eq_zero.mp
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero ({x}:Finset K)
    · rw [Finset.card_singleton]
      exact (degree_sub_le Q 1).trans_lt (max_lt_iff.mpr ⟨deg,by simp⟩)
    · intro y hy
      have e : Q.eval x=1 := by
        change Q.eval x=x^0 at atPen
        rwa [pow_zero] at atPen
      rw [Finset.mem_singleton.mp hy,eval_sub,e,eval_one,sub_self]
  change (2:K)•mat (minTailMatrix A).transpose (clockWeightedPower (minTail b) (minTailY A) 1)=
    clockWeightedPower (minTail b) (minTailY A) 2+clockWeightedPolynomial (minTailH A b) (minTailY A) Q at law
  rw [one] at law
  have base : clockWeightedPower (minTail b) (minTailY A) 1=(fun i=>minTailY A i*minTail b i) := by
    funext i
    simp only [clockWeightedPower,clockWeightedRow,pow_one]
  rw [base] at law
  refine law.trans ?_
  funext i
  simp only [clockWeightedPower,clockWeightedPolynomial,clockWeightedRow,Pi.add_apply,eval_one,one_mul]

theorem actual_minimum_literal_b_alignment
    (strict : ∀ i k,i≤ k → A i k=0) {t : Fin 18} (P : MinimumProtectedAligned A b t) :
    mat (minTailMatrix A).transpose (minTail b)=diag (minTailY A) (minTail b) := by
  rw [literal_six_transpose_restrict strict,P.alignment]
  rfl

#print axioms actual_minimum_literal_b_adjoints
#print axioms actual_minimum_literal_h_adjoints
#print axioms actual_minimum_literal_quadratic_adjoint
#print axioms actual_minimum_literal_b_alignment

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
