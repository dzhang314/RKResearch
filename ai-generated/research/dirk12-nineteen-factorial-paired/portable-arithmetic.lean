module

/-! Mathlib-free arithmetic checks; they do not check the tableau's order. -/@[expose] public section
namespace DIRK12FactorialNineteenPortable

abbrev denominator : Nat := 16907942895782400000
abbrev fac12 : Nat := 1*2*3*4*5*6*7*8*9*10*11*12

theorem denominator_paid : denominator ∣ fac12^5 := by decide +kernel
theorem previous_exponent_unpaid : ¬ denominator ∣ fac12^4 := by decide +kernel

theorem bush_tall_gcd :
    Nat.gcd 496733 3749711712530761561452796931 = 1 := by decide +kernel

theorem bush_mixed_bezout :
    (-208128 : Int)*496733+(-212801)*(-485825)=1 := by decide +kernel

#print axioms denominator_paid
#print axioms previous_exponent_unpaid
#print axioms bush_tall_gcd
#print axioms bush_mixed_bezout

end DIRK12FactorialNineteenPortable
