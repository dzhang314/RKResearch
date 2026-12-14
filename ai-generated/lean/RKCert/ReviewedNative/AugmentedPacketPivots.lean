module

public import RKCert.ReviewedNative.AugmentedIntegerPacket

public section

namespace RKResearch.Certified.Graded.AugmentedOrder.IntegerPacket

open scoped BigOperators

variable {s k : ℕ}

/-- For a basis with checked pivot normalization, every pivot equation
is automatic, even for a column not known to belong to the span. -/
theorem rep_of_nonpivots (T : IntegerPacket s) (missing : Fin k → Fin (s+1))
    (diagonal : ∀ i j, entry (T.pivot i) (T.rows j) = if j=i then T.scale else 0)
    (cover : ∀ j, (∃ i, T.pivot i=j) ∨ (∃ i, missing i=j))
    (v : ICol s) (h : ∀ j, T.scale * entry (missing j) v =
      ∑ i : Fin T.rank, entry (T.pivot i) v * entry (missing j) (T.rows i)) :
    T.rep v := by
  intro j
  rcases cover j with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [Finset.sum_eq_single i]
    · simp [diagonal, mul_comm]
    · intro l _ hl
      simp [diagonal, hl]
    · simp
  · exact h i

end RKResearch.Certified.Graded.AugmentedOrder.IntegerPacket
