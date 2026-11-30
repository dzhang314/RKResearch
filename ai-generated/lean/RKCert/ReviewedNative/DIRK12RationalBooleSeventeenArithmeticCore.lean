module

public import Init

@[expose] public section

namespace RKCert.ReviewedNative.DIRK12RationalBooleSeventeenArithmeticCore

def D : Nat := 5039374016687003004211200

theorem denominator_factors :
    D = 2^12*3^14*5^2*7^3*11^2*13*17^2*19*23*151 := by decide

theorem paid_factorial_value : (1*2*3*4*5*6*7*8*9*10*11*12 : Nat) = 479001600 := by decide

theorem factorial_divides_denominator : (479001600 : Nat) ∣ D := by decide

theorem extra_prime : 13 ∣ D ∧ ¬ 13 ∣ (479001600 : Nat) := by decide

theorem bush_and_mixed_denominators :
    15519651840 ∣ D^13 ∧ 3103930368 ∣ D^13 := by decide

theorem next_integer_bezout : (40853 : Int)*(-135139)+60768*90851 = 1 := by decide

/-- The two normalized numerators cannot vanish together under the
coefficient-ring map. No domain or order hypothesis is needed. -/
theorem next_numerators_not_both_zero {R : Type u} [Lean.Grind.CommRing R]
    (h01 : (1 : R) ≠ 0) : ¬ ((-135139 : R) = 0 ∧ (90851 : R) = 0) := by
  rintro ⟨ha,hb⟩
  have he : (40853 : R)*(-135139)+60768*90851=1 := by grind
  have hz : (40853 : R)*(-135139)+60768*90851=0 := by
    rw [ha,hb]
    grind
  exact h01 (he.symm.trans hz)

#print axioms denominator_factors
#print axioms factorial_divides_denominator
#print axioms extra_prime
#print axioms bush_and_mixed_denominators
#print axioms next_integer_bezout
#print axioms next_numerators_not_both_zero
end RKCert.ReviewedNative.DIRK12RationalBooleSeventeenArithmeticCore
