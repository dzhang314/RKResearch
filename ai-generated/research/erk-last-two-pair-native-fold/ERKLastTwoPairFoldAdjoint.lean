module

public import ERKLastTwoPairFold

@[expose] public section

/-! # Exact incoming-row terms under a physical two-pair fold -/
namespace RKResearch.Certified.Graded.Reverse
open RKResearch FiniteRootedTree
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] {n : ℕ}
variable {A : Matrix (Fin (n+2)) (Fin (n+2)) K}

abbrev pairPrefix (A : Matrix (Fin (n+2)) (Fin (n+2)) K) :=
  prefixMatrix A (pairPrefixBound n)

/-- Advance a physical pair contrast, and then fold its input.
This includes the actual terminal-to-penultimate tap if present. -/
def terminalPairAdvance (A : Matrix (Fin (n+2)) (Fin (n+2)) K)
    (x z : Fin n) (i : Fin (n+2)) (r : Fin n) : Fin n → K :=
  terminalPairFold x z (A i) - pairPrefix A r

private theorem row_transpose_action {ι : Type*} [Fintype ι]
    (T : Matrix ι ι K) (u v : ι → K) :
    row (Tᵀ *ᵥ u) v = row u (T *ᵥ v) := by
  simp only [row_apply,Matrix.mulVec_transpose,Matrix.dotProduct_mulVec]

theorem terminalPairFold_transpose (strict : ∀ i j,i≤j → A i j=0)
    (x z : Fin n) (u : Fin (n+2) → K) :
    terminalPairFold x z (Aᵀ *ᵥ u) =
      (pairPrefix A)ᵀ *ᵥ terminalPairFold x z u +
        u (pairPenult n) • terminalPairAdvance A x z (pairPenult n) z +
        u (pairLast n) • terminalPairAdvance A x z (pairLast n) x := by
  funext i
  let v : Fin n → K := coordinate i
  let a : Fin (n+2) → K := A *ᵥ terminalPairCopy x z v
  have lift : prefixRestrict (pairPrefixBound n) (terminalPairCopy x z v) = v := by
    funext k
    exact terminalPairCopy_left x z v k
  have preserve : prefixRestrict (pairPrefixBound n) a = pairPrefix A *ᵥ v := by
    rw [← prefix_mulVec strict (pairPrefixBound n),lift]
  have ep : a (pairPenult n) - a (pairIn z) =
      row (terminalPairAdvance A x z (pairPenult n) z) v := by
    have hz : a (pairIn z)=(pairPrefix A *ᵥ v) z := congrFun preserve z
    rw [hz,terminalPairAdvance]
    change row (A (pairPenult n)) (terminalPairCopy x z v) - row (pairPrefix A z) v = _
    rw [←terminalPairFold_read]
    simp only [row_apply,sub_dotProduct]
  have et : a (pairLast n) - a (pairIn x) =
      row (terminalPairAdvance A x z (pairLast n) x) v := by
    have hx : a (pairIn x)=(pairPrefix A *ᵥ v) x := congrFun preserve x
    rw [hx,terminalPairAdvance]
    change row (A (pairLast n)) (terminalPairCopy x z v) - row (pairPrefix A x) v = _
    rw [←terminalPairFold_read]
    simp only [row_apply,sub_dotProduct]
  have output := terminalPairFold_error x z u a
  rw [preserve,ep,et,←row_transpose_action (pairPrefix A) (terminalPairFold x z u) v] at output
  have out : row u a = row (terminalPairFold x z (Aᵀ *ᵥ u)) v := by
    rw [terminalPairFold_read,row_transpose_action]
  rw [out] at output
  have reads : row (terminalPairFold x z (Aᵀ *ᵥ u)) v =
      row ((pairPrefix A)ᵀ *ᵥ terminalPairFold x z u +
        u (pairPenult n) • terminalPairAdvance A x z (pairPenult n) z +
        u (pairLast n) • terminalPairAdvance A x z (pairLast n) x) v := by
    change _ = (((pairPrefix A)ᵀ *ᵥ terminalPairFold x z u +
      u (pairPenult n) • terminalPairAdvance A x z (pairPenult n) z +
      u (pairLast n) • terminalPairAdvance A x z (pairLast n) x) ⬝ᵥ v)
    simp only [add_dotProduct,smul_dotProduct,smul_eq_mul]
    change row (terminalPairFold x z (Aᵀ *ᵥ u)) v =
      row ((pairPrefix A)ᵀ *ᵥ terminalPairFold x z u) v +
      u (pairPenult n) * row (terminalPairAdvance A x z (pairPenult n) z) v +
      u (pairLast n) * row (terminalPairAdvance A x z (pairLast n) x) v
    exact (sub_eq_iff_eq_add.mp output).trans (by ring)
  simpa only [v,row_coordinate] using reads

theorem terminalPairFold_reflectedStageRow
    (strict : ∀ i j,i≤j → A i j=0) (x z : Fin n) (b : Fin (n+2) → K)
    (hx : nodes A (pairLast n)=nodes A (pairIn x))
    (hz : nodes A (pairPenult n)=nodes A (pairIn z)) (j : ℕ) :
    terminalPairFold x z (reflectedStageRow A b j) =
      reflectedStageRow (pairPrefix A) (terminalPairFold x z b) j +
        ((j+1:ℕ):K) •
          (reflectedStageWeight A b j (pairPenult n) •
            terminalPairAdvance A x z (pairPenult n) z +
          reflectedStageWeight A b j (pairLast n) •
            terminalPairAdvance A x z (pairLast n) x) := by
  rw [reflectedStageRow, map_sub,map_smul,terminalPairFold_transpose strict,
    terminalPairFold_clocks strict x z hx hz b j,
    terminalPairFold_clocks strict x z hx hz b (j+1),reflectedStageRow]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply,smul_eq_mul]
  ring

/-- No term beyond the prefix feeds the penultimate physical stage,
so this folded advance is the actual difference of two incoming rows. -/
theorem terminalPairAdvance_penult
    (strict : ∀ i j,i≤j → A i j=0) (x z : Fin n) :
    terminalPairAdvance A x z (pairPenult n) z =
      prefixRestrict (pairPrefixBound n) (A (pairPenult n) - A (pairIn z)) := by
  rw [terminalPairAdvance,terminalPairFold_apply,strict _ _ le_rfl,
    strict _ _ (Fin.le_last _),zero_smul,zero_smul,add_zero,add_zero,map_sub]
  rfl

#print axioms terminalPairFold_transpose
#print axioms terminalPairFold_reflectedStageRow
#print axioms terminalPairAdvance_penult

end
end RKResearch.Certified.Graded.Reverse
