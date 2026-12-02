module

public import ERKLinearTailAdvance

@[expose] public section

/-! # Pointwise exact forward transport for a two-row linear tail -/
namespace RKResearch.Certified.Graded.Reverse
open RKResearch
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] {n : ℕ}
variable {A : Matrix (Fin (n+2)) (Fin (n+2)) K}

/-- The original prefix of an exact two-tail readback is its input. -/
theorem prefix_restrict_linearTailCopy (P T v : Fin n→K) :
    prefixRestrict (pairPrefixBound n) (linearTailCopy P T v)=v := by
  funext i
  exact linearTailCopy_left P T v i

private theorem coordinate_weight_evaluates {m : ℕ} (i : Fin m) (v : Fin m→K) :
    row (coordinate i) v=v i := by
  rw [row_apply,dotProduct_comm,←row_apply,row_coordinate]

/-- A copied numerical vector has its entire true advance copied
if and only if its measured penultimate discrepancy vanishes.
The generic output-error identity is used at each coordinate row,
not only for the original method's particular output weights. -/
theorem linearTail_advance_exact_iff
    (strict : ∀ i j, i≤j → A i j=0) (P T : Fin n→K)
    (r : Fin (n+2)→K) (rt : r (pairLast n)≠0)
    (fold : linearTailFold P T r=0)
    (advanceFold : linearTailFold P T (mat A.transpose r)=0)
    (u : Fin n→K) :
    mat A (linearTailCopy P T u)=linearTailCopy P T (mat (prefixMatrix A (pairPrefixBound n)) u) ↔
      row (linearTailPenultAdvance A P) u=0 := by
  constructor
  · intro h
    have e := linearTail_penult_advance strict P T u
    rw [h,linearTailCopy_penult,sub_self] at e
    exact e.symm
  · intro h
    funext i
    have e := linearTail_advanced_error_one_direction strict P T (coordinate i) r rt fold advanceFold u
    rw [h,mul_zero,linearTailFold_read,coordinate_weight_evaluates,coordinate_weight_evaluates] at e
    exact sub_eq_zero.mp e

#print axioms prefix_restrict_linearTailCopy
#print axioms linearTail_advance_exact_iff

end
end RKResearch.Certified.Graded.Reverse
