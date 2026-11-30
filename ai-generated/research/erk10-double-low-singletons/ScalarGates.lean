module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace RKResearch.ERK10.DoubleLow

variable {K : Type*} [Field K]

/-- On the honest length-three Newton chain, two consecutive clocks
compare the same top and penultimate moments. No second clock word,
nonzero penultimate, or sign assumption is needed. -/
theorem paid_three_penultimate {T P Q y₀ y₁ ρ₀ ρ₁ : K} (live : T≠0)
    (gap : y₀≠y₁)
    (h₀ : y₀*P+ρ₀*T=4*T) (h₁ : y₁*P+ρ₁*T=3*T)
    (l₀ : y₀*Q+ρ₀*P=3*P) (l₁ : y₁*Q+ρ₁*P=2*P) : P=0 := by
  have e₀ : y₀*(T*Q-P^2)+T*P=0 := by linear_combination T*l₀-P*h₀
  have e₁ : y₁*(T*Q-P^2)+T*P=0 := by linear_combination T*l₁-P*h₁
  have d : (y₀-y₁)*(T*Q-P^2)=0 := by linear_combination e₀-e₁
  have small : T*Q-P^2=0 := (mul_eq_zero.mp d).resolve_left (sub_ne_zero.mpr gap)
  rw [small,mul_zero,zero_add] at e₀
  exact (mul_eq_zero.mp e₀).resolve_left live

/-- The moment constraints from the three killed Newton reads, in a
pivot-free form. This keeps the branch `M₀=0` in the arithmetic. -/
theorem moment_hankel_gate {a M₀ M₁ M₂ M₃ : K}
    (h₀ : M₁=a*M₀) (h₁ : M₂=a*M₁) (h₂ : M₃=a*M₂) :
    M₀*M₂=M₁^2 ∧ M₀*M₃=M₁*M₂ := by
  constructor
  · linear_combination M₀*h₁-M₁*h₀
  · linear_combination M₀*h₂-M₂*h₀

/-- A three-slot old prefix cannot have both simultaneous size-eight
reads related pointwise by `2 β₂=β₁Y`, with different first two
reflected clocks and a live off-endpoint terminal weight. `f₀,f₁`
are the one-clock payments for the shifted row, with terminal factors
already cleared. -/
theorem simultaneous_reflected_two_band_collapse [CharZero K]
    {y₀ y₁ y₂ a₀ a₁ g₁ g₂ : K} (ny : y₂≠0) (ng : g₂≠0)
    (f₀ : 2*y₀*a₀+y₂=4*a₀*y₂) (f₁ : 2*y₁*a₁+y₂=3*a₁*y₂)
    (q₁ : y₁*g₁+g₂=2*a₁*g₂) (q₀ : y₀*a₀*g₁+a₁*g₂=3*a₀*a₁*g₂) : y₀=y₁ := by
  have u₀ : a₀≠0 := by
    intro z
    exact ny (by simpa only [z,mul_zero,zero_mul,zero_add] using f₀)
  have u₁ : a₁≠0 := by
    intro z
    exact ny (by simpa only [z,mul_zero,zero_mul,zero_add] using f₁)
  have v : g₂*(y₀*a₀*(2*a₁-1)+y₁*a₁*(1-3*a₀))=0 := by
    linear_combination y₁*q₀-y₀*a₀*q₁
  have vv := (mul_eq_zero.mp v).resolve_left ng
  have w : y₂*(a₁-a₀-a₀*a₁)=0 := by
    linear_combination 2*vv-(2*a₁-1)*f₀-(1-3*a₀)*f₁
  have c := (mul_eq_zero.mp w).resolve_left ny
  have z : (2:K)*a₀*a₁*(y₀-y₁)=0 := by linear_combination a₁*f₀-a₀*f₁-y₂*c
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) u₀) u₁))

#print axioms paid_three_penultimate
#print axioms moment_hankel_gate
#print axioms simultaneous_reflected_two_band_collapse
end RKResearch.ERK10.DoubleLow
