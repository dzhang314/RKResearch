module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5ZeroPoolSeven

open Lean.Grind

theorem headAndSupport (head support : Nat)
    (count : 17 = 8 + 2 + head)
    (momentLower : 7 ≤ support) (within : support ≤ head) :
    head = 7 ∧ support = 7 := by omega

theorem gradeBudget :
    (3:Nat)+4=7 ∧ 4+4=8 ∧ 3+3=6 ∧ 4+9=13 ∧ 6+7=13 ∧
    7-1>3 ∧ 7-1>4 := by decide

variable {R : Type} [CommRing R]

theorem lowerProductRefund (h v w u : R) (vtrue : v=w+u) :
    h*w=h*v-h*u := by
  have hh := congrArg (fun z : R => h*z) vtrue
  grind only

theorem localizedMaskSquare (v w u P u₈ : R)
    (vtrue : v=w+u) (sq : v*v=w*P+u₈) :
    w*w+(u+u-P)*w+u*u-u₈=0 := by
  have h₁ := congrArg (fun z : R => z*v) vtrue
  have h₂ := congrArg (fun z : R => (w+u)*z) vtrue
  grind only

end RKResearch.DIRK14.M5ZeroPoolSeven

#print axioms RKResearch.DIRK14.M5ZeroPoolSeven.headAndSupport
#print axioms RKResearch.DIRK14.M5ZeroPoolSeven.lowerProductRefund
#print axioms RKResearch.DIRK14.M5ZeroPoolSeven.localizedMaskSquare
