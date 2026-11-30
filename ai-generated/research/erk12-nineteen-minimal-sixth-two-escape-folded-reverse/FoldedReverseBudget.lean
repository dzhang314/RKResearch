module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.FoldedReverseBudget

/-- A copy at or after its earliest reverse representative cannot create
    a tap from a later representative into an earlier receiver. -/
theorem copyKeepsStrict (source replica target : Nat)
    (earliest : source ≤ replica) (tap : replica < target) :
    source < target := by omega

theorem costOnSuffix (d j : Nat) (hd : 0 < d)
    (hj : 2 ≤ j) (pay : d ≤ 6-j) : d ≤ 4 ∧ d-1+j ≤ 5 := by omega

theorem splitPivotDegree (j k : Nat) (jlo : 2 ≤ j) (jhi : j ≤ 4)
    (marks : k ≤ 4-j) : k+2 ≤ 4 ∧ k+1+j ≤ 5 := by omega

def runWord {α : Type} (advance mark : α → α) : List Bool → α → α
  | [], z => z
  | true::ops, z => runWord advance mark ops (advance z)
  | false::ops, z => runWord advance mark ops (mark z)

/-- An exact restriction at each paid original state preserves the complete
    ordered word, including all intermediate grades. -/
theorem paidWordTransport {α β : Type} (origA origC : α → α)
    (foldA foldC : β → β) (restrict : α → β) (Good : Nat → α → Prop)
    (stepA : ∀ d z, d < 4 → Good d z →
      Good (d+1) (origA z) ∧ restrict (origA z) = foldA (restrict z))
    (stepC : ∀ d z, d < 4 → Good d z →
      Good (d+1) (origC z) ∧ restrict (origC z) = foldC (restrict z))
    (ops : List Bool) (d : Nat) (z : α) (paid : d + ops.length ≤ 4)
    (good : Good d z) :
    Good (d + ops.length) (runWord origA origC ops z) ∧
      restrict (runWord origA origC ops z) =
        runWord foldA foldC ops (restrict z) := by
  induction ops generalizing d z with
  | nil => exact ⟨good, rfl⟩
  | cons op ops ih =>
    have hlo : d < 4 := by simp at paid; omega
    have hnext : d+1 + ops.length ≤ 4 := by simp at paid; omega
    have hsum : d+1 + ops.length = d + (op::ops).length := by simp; omega
    cases op with
    | false =>
      obtain ⟨g, h⟩ := stepC d z hlo good
      obtain ⟨g', h'⟩ := ih (d+1) (origC z) hnext g
      rw [hsum] at g'
      exact ⟨g', h'.trans (congrArg (runWord foldA foldC ops) h)⟩
    | true =>
      obtain ⟨g, h⟩ := stepA d z hlo good
      obtain ⟨g', h'⟩ := ih (d+1) (origA z) hnext g
      rw [hsum] at g'
      exact ⟨g', h'.trans (congrArg (runWord foldA foldC ops) h)⟩

theorem availableDistinct (n : Nat) (h : 12 ≤ n) : 7 ≤ n := by omega

end RKCert.Research.ERK12.FoldedReverseBudget
