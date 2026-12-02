module

public import ERKLinearTailFold

@[expose] public section

/-! # The genuine unary advance through a two-row linear tail graph -/
namespace RKResearch.Certified.Graded.Reverse
open RKResearch
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] {n : ℕ}
variable {A : Matrix (Fin (n+2)) (Fin (n+2)) K}

/-- The actual incoming penultimate row minus the advance of its
retained readback. This row evaluates the next unary discrepancy. -/
def linearTailPenultAdvance (A : Matrix (Fin (n+2)) (Fin (n+2)) K) (P : Fin n→K) :
    Fin n→K :=
  prefixRestrict (pairPrefixBound n) (A (pairPenult n)) - mat (prefixMatrix A (pairPrefixBound n)).transpose P

private theorem linearTail_mat_row_prefix
    (strict : ∀ i j,i≤j → A i j=0) (P T u : Fin n→K)
    (i : Fin (n+2)) (before : i.val≤n) :
    mat A (linearTailCopy P T u) i=row (prefixRestrict (pairPrefixBound n) (A i)) u := by
  change (∑ j : Fin (n+2), A i j*linearTailCopy P T u j)=_
  have no (j : Fin (n+2)) (late : n≤j.val) :
      A i j*linearTailCopy P T u j=0 := by
    have ij : i≤j := before.trans late
    rw [strict i j ij,zero_mul]
  rw [←sum_prefix_zero_tail (pairPrefixBound n) _ no]
  simp only [row_apply,dotProduct,prefixRestrict_apply,linearTailCopy_left]

theorem linearTail_mat_prefix
    (strict : ∀ i j,i≤j → A i j=0) (P T u : Fin n→K) :
    prefixRestrict (pairPrefixBound n) (mat A (linearTailCopy P T u))=mat (prefixMatrix A (pairPrefixBound n)) u := by
  funext i
  rw [prefixRestrict_apply,linearTail_mat_row_prefix strict P T u (pairIn i) (by
    change i.val≤n
    exact i.isLt.le)]
  rfl

/-- The literal difference at penultimate between the actual unary
advance and advancing after readback is exactly the named row. -/
theorem linearTail_penult_advance
    (strict : ∀ i j,i≤j → A i j=0) (P T u : Fin n→K) :
    mat A (linearTailCopy P T u) (pairPenult n)-row P (mat (prefixMatrix A (pairPrefixBound n)) u)=
      row (linearTailPenultAdvance A P) u := by
  rw [linearTail_mat_row_prefix strict P T u (pairPenult n) (by exact le_rfl)]
  have sub (f g : Fin n→K) : row (f-g) u=row f u-row g u := by
    simp only [row_apply,sub_dotProduct]
  rw [linearTailPenultAdvance,sub,row_mat_transpose]

/-- Suppose the original first reflected row and its first true
advance both aggregate to zero on the copied graph. Applying a
genuine unary advance to any copied vector changes the output by
the single literal penultimate discrepancy. -/
theorem linearTail_advanced_error_one_direction
    (strict : ∀ i j,i≤j → A i j=0) (P T : Fin n→K)
    (b r : Fin (n+2)→K) (rt : r (pairLast n)≠0)
    (fold : linearTailFold P T r=0)
    (advanceFold : linearTailFold P T (mat A.transpose r)=0)
    (u : Fin n→K) :
    row b (mat A (linearTailCopy P T u)) -
      row (linearTailFold P T b) (mat (prefixMatrix A (pairPrefixBound n)) u) =
      (b (pairPenult n)-b (pairLast n)*(r (pairPenult n)/r (pairLast n)))*
        row (linearTailPenultAdvance A P) u := by
  let v := mat A (linearTailCopy P T u)
  have zero : row r v=0 := by
    change row r (mat A (linearTailCopy P T u))=0
    rw [←row_mat_transpose,←linearTailFold_read,advanceFold]
    simp [row_apply]
  have e := linearTailFold_error_one_direction P T b r v rt zero
    (by rw [fold]; simp [row_apply])
  change row b v-row (linearTailFold P T b) (prefixRestrict (pairPrefixBound n) v)=
    (b (pairPenult n)-b (pairLast n)*(r (pairPenult n)/r (pairLast n)))*
      (v (pairPenult n)-row P (prefixRestrict (pairPrefixBound n) v)) at e
  rw [show prefixRestrict (pairPrefixBound n) v=mat (prefixMatrix A (pairPrefixBound n)) u from
    linearTail_mat_prefix strict P T u] at e
  change row b v-row (linearTailFold P T b) (mat (prefixMatrix A (pairPrefixBound n)) u)=
    (b (pairPenult n)-b (pairLast n)*(r (pairPenult n)/r (pairLast n)))*
      (mat A (linearTailCopy P T u) (pairPenult n)-row P (mat (prefixMatrix A (pairPrefixBound n)) u)) at e
  rwa [linearTail_penult_advance strict P T u] at e

#print axioms linearTail_mat_prefix
#print axioms linearTail_penult_advance
#print axioms linearTail_advanced_error_one_direction

end
end RKResearch.Certified.Graded.Reverse
