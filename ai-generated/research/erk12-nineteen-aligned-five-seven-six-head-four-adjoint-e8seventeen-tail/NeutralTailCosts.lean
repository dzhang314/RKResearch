module
public import Init

@[expose] public section

namespace ERK12.NonfixedNeutralTail

/-- When both actual factors contribute positive grade, a changed factor
of grade ten leaves no payment for anything above the clock. -/
theorem productSplit (p q : Nat) (h : p + q ≤ 11) :
    (p ≤ 9 ∧ q ≤ 9) ∨ (10 ≤ p ∧ q ≤ 1) ∨ (10 ≤ q ∧ p ≤ 1) := by
  omega

/-- The exact three successors leave the fourth honest row at 16. -/
theorem literalTail (fourth fifth : Nat)
    (h : fifth = fourth + 1) (h' : 18 = fifth + 1) :
    fourth = 16 ∧ fifth = 17 := by
  omega

end ERK12.NonfixedNeutralTail
