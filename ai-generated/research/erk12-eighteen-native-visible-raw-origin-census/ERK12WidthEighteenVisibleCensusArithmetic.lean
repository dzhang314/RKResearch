module
public import Init
import Init.Omega

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

/-- Exhaustive numerical sextic raw-origin audit. This is a
standalone natural-number lemma; the true tableau meaning
of each input is paid separately. -/
theorem visible_high_zero_tuple_nat (z r l o : Nat)
    (six : 6 ≤ z) (pos : 1 ≤ r) (oc : o ≤ 1)
    (debit : z+2*r ≤ 10) (labels : l+r ≤ 4) (law : z=5-r+l+o) :
    (z=6 ∧ r=2 ∧ l=2 ∧ o=1) ∨ (z=6 ∧ r=1 ∧ l=1 ∧ o=1) ∨
      (z=6 ∧ r=1 ∧ l=2 ∧ o=0) ∨ (z=7 ∧ r=1 ∧ l=2 ∧ o=1) ∨
      (z=7 ∧ r=1 ∧ l=3 ∧ o=0) ∨ (z=8 ∧ r=1 ∧ l=3 ∧ o=1) := by
  have hz : z=6 ∨ z=7 ∨ z=8 := by omega
  rcases hz with h6|h7|h8
  · have hr : r=1 ∨ r=2 := by omega
    rcases hr with h1|h2
    · by_cases h : o=0
      · exact Or.inr (Or.inr (Or.inl ⟨h6,h1,by omega,h⟩))
      · exact Or.inr (Or.inl ⟨h6,h1,by omega,by omega⟩)
    · exact Or.inl ⟨h6,h2,by omega,by omega⟩
  · have r1 : r=1 := by omega
    by_cases h : o=0
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h7,r1,by omega,h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h7,r1,by omega,by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h8,by omega,by omega,by omega⟩))))

#print axioms visible_high_zero_tuple_nat
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
