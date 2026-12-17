module

public import RKCert.ReviewedNative.RootedClockOneReverseRefund
public import Mathlib.Algebra.Field.ZMod

import Mathlib.LinearAlgebra.Matrix.Notation

public section

open RKResearch.Certified.Graded RKResearch.Certified.Graded.Reverse
open scoped Matrix

namespace RootedRefundReverseFixture

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def A : Matrix (Fin 3) (Fin 3) (ZMod 5) := !![0, 0, 0; 1, 0, 0; 0, 1, 0]
def b : Fin 3 → ZMod 5 := ![3, 1, 2]
def v : Fin 3 → ZMod 5 := ![0, 1, 0]
def r : Fin 3 → ZMod 5 := ![4, 1, 0]
def refunded : Matrix (Fin 3) (Fin 3) (ZMod 5) :=
  RootedRefund.edited A (mat A v) r

/-- A real rank change in a small reflected flag: this edit erases
the original first seed without moving the stage clocks. -/
theorem first_seed_refunded :
    row b v ≠ 0 ∧ reflectedStageRow refunded b 0 = 0 ∧
    primitiveBack refunded b 0 < primitiveBack A b 0 := by
  have clock : diag (reflectedClock A) v = 0 := by
    funext i
    exact (by decide +kernel : ∀ j : Fin 3, diag (reflectedClock A) v j = 0) i
  have same : nodes refunded = nodes A := by
    funext i
    exact (by decide +kernel : ∀ j : Fin 3, nodes refunded j = nodes A j) i
  have select : row r v = 1 := by decide +kernel
  have entry : r ∈ primitiveBack A b 0 := by
    have scale : r = (3 : ZMod 5) • reflectedStageRow A b 0 := by
      funext i
      exact (by decide +kernel : ∀ j : Fin 3,
        r j = ((3 : ZMod 5) • reflectedStageRow A b 0) j) i
    rw [scale]
    exact (primitiveBack A b 0).smul_mem _ (Submodule.mem_span_singleton_self _)
  refine ⟨by decide +kernel, ?_,
    RootedRefund.primitiveBack_refund_clock_one_lt clock same select entry
      (fun j h => (Nat.not_lt_zero j h).elim) le_rfl⟩
  funext i
  exact (by decide +kernel : ∀ j : Fin 3, reflectedStageRow refunded b 0 j = 0) i

end RootedRefundReverseFixture

#print axioms RKResearch.Certified.Graded.RootedRefund.primitiveBack_refund_clock_one_lt
#print axioms RKResearch.Certified.Graded.RootedRefund.refund_unit_order_twelve_default
#print axioms RootedRefundReverseFixture.first_seed_refunded
