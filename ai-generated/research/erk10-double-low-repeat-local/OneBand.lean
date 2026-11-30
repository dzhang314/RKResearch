module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace RKResearch.ERK10.DoubleLow

variable {K : Type*} [Field K]

/-- Three exact reflected reads cannot cross the same two distinct
literal old clocks in only one advance. Both equations have paid size
seven; the advance is earned live rather than assumed. -/
theorem simultaneous_reflected_three_one_band {u w a : K} (off : w≠0)
    (h : 2*u*a+w=3*a*w) (g : 3*u*a+w=4*a*w) : u=w := by
  have live : a≠0 := by
    intro z
    exact off (by simpa only [z,mul_zero,zero_mul,zero_add] using h)
  have read : a*(u-w)=0 := by linear_combination g-h
  exact sub_eq_zero.mp ((mul_eq_zero.mp read).resolve_left live)

#print axioms simultaneous_reflected_three_one_band
end RKResearch.ERK10.DoubleLow
