module

/-! Mathlib-free arithmetic receipts. They do not purport to prove HasOrder. -/@[expose] public section
namespace DIRK12FactorialBooleEighteenPortable
abbrev denominator : Nat := 1656978403786675200000
abbrev fac12 : Nat := 1*2*3*4*5*6*7*8*9*10*11*12

theorem denominator_factorization : denominator=2^13*3^10*5^5*7^7*11^3 := by decide +kernel
theorem denominator_paid : denominator ∣ fac12^7 := by decide +kernel
theorem previous_exponent_unpaid : ¬ denominator ∣ fac12^6 := by decide +kernel
theorem both_next_denominators : 139676866560 ∣ denominator^13 ∧ 27935373312 ∣ denominator^13 := by
  decide +kernel
theorem bush_mixed_bezout : (-208128 : Int)*496733+(-212801)*(-485825)=1 := by decide +kernel

#print axioms denominator_factorization
#print axioms denominator_paid
#print axioms previous_exponent_unpaid
#print axioms both_next_denominators
#print axioms bush_mixed_bezout
end DIRK12FactorialBooleEighteenPortable
