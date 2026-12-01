module
public import ERKNativeLiteralSixFourthTap
public import RKCert.ReviewedNative.WeightedClockBand

@[expose] public section
namespace RKResearch.Certified.Graded.ERK11BudgetFive

open RKResearch ERK11PaidPrefix Polynomial RKCert.Endpoint
open scoped Matrix BigOperators
noncomputable section

variable {K : Type*} [Field K] {n : ℕ}
variable {A : Matrix (Fin (n+6)) (Fin (n+6)) K} {b v : Fin (n+6)→ K}

theorem literal_six_matrix_strict (strict : ∀ i j,i≤ j→ A i j=0) :
    ∀ i j,i≤ j→ literalTailSixMatrix n A i j=0 := by
  intro i j ij
  apply strict
  show n+i.val≤ n+j.val
  omega

/-- Reverse restriction to a final physical block requires no
support restriction on the original adjoint row: strictness
makes all earlier physical inputs zero at each retained tap. -/
theorem literal_six_transpose_restrict (strict : ∀ i j,i≤ j→ A i j=0)
    (u : Fin (n+6)→ K) :
    mat (literalTailSixMatrix n A).transpose (literalTailSix n u)
      = literalTailSix n (mat A.transpose u) := by
  funext i
  change (∑ j : Fin 6,A (Fin.natAdd n j) (Fin.natAdd n i)*u (Fin.natAdd n j)) =
    ∑ j : Fin (n+6),A j (Fin.natAdd n i)*u j
  rw [Fin.sum_univ_add (a:=n) (b:=6)]
  have zero : (∑ j : Fin n,A (Fin.castAdd 6 j) (Fin.natAdd n i)*u (Fin.castAdd 6 j))=0 := by
    apply Finset.sum_eq_zero
    intro j _
    have le : Fin.castAdd 6 j ≤ Fin.natAdd n i := by
      change j.val≤ n+i.val
      have lt:=j.isLt
      omega
    rw [strict _ _ le,zero_mul]
  rw [zero,zero_add]

theorem literal_six_weighted_eval (y h : Fin (n+6)→ K) (P : K[X]) :
    literalTailSix n (weightedEval y h P)=weightedEval (literalTailSix n y) (literalTailSix n h) P := by
  funext i
  change weightedEval y h P (Fin.natAdd n i)=weightedEval _ _ P i
  rw [weightedEval_apply,weightedEval_apply]

private theorem strict_raw_six_pow (M : Matrix (Fin 6) (Fin 6) K)
    (strict : ∀ i j,i≤ j→ M i j=0) (u : Fin 6→ K) (q : ℕ) :
    (mat M^q) u=run M q u := by
  induction q with
  | zero => rw [pow_zero];rfl
  | succ q ih =>
    rw [pow_succ']
    change M *ᵥ ((mat M^q) u)=lowerStep M (run M q u)
    rw [ih,lowerStep_mulVec M strict]

theorem strict_raw_six_tap_word (M : Matrix (Fin 6) (Fin 6) K)
    (strict : ∀ i j,i≤ j→ M i j=0) (b u : Fin 6→ K) (q : ℕ) :
    tap M b q u=wordTap M b q u := by
  change row b ((mat M^q) u)=wordTap M b q u
  rw [strict_raw_six_pow M strict u q]
  rfl

variable [CharZero K]

/-- Literal ordinary and clocked matrix reads, with no HasOrder on M. -/
theorem literal_six_raw_tap (strict : ∀ i j,i≤ j→ A i j=0)
    (late : LateAt n v) (q : ℕ) :
    tap (literalTailSixMatrix n A) (literalTailSix n b) q (literalTailSix n v)=tap A b q v := by
  rw [strict_raw_six_tap_word _ (literal_six_matrix_strict strict),literal_tail_six_tap strict late]

theorem literal_six_raw_clocked_tap (strict : ∀ i j,i≤ j→ A i j=0)
    (late : LateAt n v) (j k : ℕ) :
    tap (literalTailSixMatrix n A) (literalTailSix n b) k
      (diag (literalTailSix n (reflectedClock A))
        ((mat (literalTailSixMatrix n A)^j) (literalTailSix n v))) =
      tap A b k (diag (reflectedClock A) ((mat A^j) v)) := by
  rw [strict_raw_six_tap_word _ (literal_six_matrix_strict strict),
    strict_raw_six_pow _ (literal_six_matrix_strict strict),literal_tail_six_clocked_tap strict late]
  rfl

#print axioms literal_six_transpose_restrict
#print axioms literal_six_raw_tap
#print axioms literal_six_raw_clocked_tap

end
end RKResearch.Certified.Graded.ERK11BudgetFive
end
