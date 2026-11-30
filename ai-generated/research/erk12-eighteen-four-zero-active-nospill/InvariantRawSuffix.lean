module

public import Init

@[expose] public section

namespace RKResearch.ERK12InvariantRawSuffix

open Lean

theorem residualPools (successors doubled raw : Nat) (hs : successors ≤ 5)
    (hd : 2 * doubled ≤ successors) (hr : raw ≤ 1) : doubled + raw ≤ 3 := by omega

theorem lateSupport (s first : Nat) (h : first + 5 = s) : s - first = 5 := by omega

theorem originNeverRemoved (s removed : Nat) (hr : removed ≤ 4)
    (hs : s + removed = 18) : 1 < s - 5 := by omega

theorem pooledTapEliminants {R : Type u} [Grind.CommRing R]
    (b₁ b₂ h₁ h₂ x y : R) :
    b₂ * (h₁*x+h₂*y) - h₂ * (b₁*x+b₂*y) = (b₂*h₁-b₁*h₂)*x ∧
    h₁ * (b₁*x+b₂*y) - b₁ * (h₁*x+h₂*y) = (b₂*h₁-b₁*h₂)*y := by
  constructor <;> grind only

theorem highHeadBudget (labels head : Nat)
    (hn : 11 ≤ labels) (h : head + 1 = labels) : 10 ≤ head := by omega

end RKResearch.ERK12InvariantRawSuffix

#print axioms RKResearch.ERK12InvariantRawSuffix.residualPools
#print axioms RKResearch.ERK12InvariantRawSuffix.lateSupport
#print axioms RKResearch.ERK12InvariantRawSuffix.originNeverRemoved
#print axioms RKResearch.ERK12InvariantRawSuffix.pooledTapEliminants
#print axioms RKResearch.ERK12InvariantRawSuffix.highHeadBudget
