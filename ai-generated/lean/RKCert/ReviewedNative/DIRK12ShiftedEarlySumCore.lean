module

public import Init

/-! Cleared scalar mixed receipts for the fixed shifted early-time sum.
Neither zero coefficient nor signed weights are omitted in this identity. -/

@[expose] public section
namespace RKResearch.Certified.DIRK12ShiftedEarlySumCore

section
variable {R : Type u} [Lean.Grind.CommRing R]

theorem reference_W4 (e1 e2 e3 j2 j3 j4 j5 : R) :
    3*e1*j4 - 4*e2*j3 + 6*e3*j2 +
      6*(j5-e1*j4+e2*j3-e3*j2) =
    6*j5 - 3*e1*j4 + 2*e2*j3 := by grind

theorem shifted_early_sum (e1 e2 d3 d4 j3 j4 j5 : R) :
    (-18*j5+15*e1*j4-10*e2*j3) - 10*j3*(d4-e1*d3-e2) =
    e1*(15*j4+10*d3*j3)-(18*j5+10*d4*j3) := by grind

theorem affine_second_clock (h b e1 : R)
    (he : 3*(1-h)+(1-b)=e1) : b=4-3*h-e1 := by grind

theorem terminal_double_pin_moment (b k : R) :
    k-(1+b)*k+b*0 = -(b*k) := by grind

end

#print axioms reference_W4
#print axioms shifted_early_sum
#print axioms affine_second_clock
#print axioms terminal_double_pin_moment

end RKResearch.Certified.DIRK12ShiftedEarlySumCore
