module

public import Init

/-! Denominator-free scalar certificates for the two distinct size-six
    pure-port obstruction. The proof connecting the genuine rooted
    residual span to these identities is in the companion paper. -/

@[expose] public section

namespace RKResearch.Certified.DIRK12TwoPurePortCutCore

section
variable {R : Type u} [Lean.Grind.CommRing R]

-- Sixty times the primitive at t of X (X − a) (X − b).
def primitive60 (a b t : R) : R :=
  15 * t ^ 4 - 20 * (a + b) * t ^ 3 + 30 * a * b * t ^ 2

-- Sixty times the primitive at t of X² (X − a) (X − b).
def primitiveX60 (a b t : R) : R :=
  12 * t ^ 5 - 15 * (a + b) * t ^ 4 + 20 * a * b * t ^ 3

theorem cleared_two_port_cut (a b : R) :
    primitive60 a b b * primitiveX60 a b a -
      primitiveX60 a b b * primitive60 a b a =
    30 * a ^ 3 * b ^ 3 * (b - a) ^ 3 := by
  unfold primitive60 primitiveX60
  grind

theorem same_clock_defects (d t : R) :
    2 * (3 * d ^ 2 * t - d ^ 3) -
      3 * d * (2 * d * t - d ^ 2) = d ^ 3 := by
  grind

theorem cleared_two_endpoints (z : R) :
    2 * z ^ 3 - 3 * z * z ^ 2 = -(z ^ 3) := by
  grind

end

#print axioms cleared_two_port_cut
#print axioms same_clock_defects
#print axioms cleared_two_endpoints

end RKResearch.Certified.DIRK12TwoPurePortCutCore
