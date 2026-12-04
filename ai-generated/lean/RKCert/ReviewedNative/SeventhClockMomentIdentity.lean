module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.LinearCombination

/-! The scalar part of the regular seventh-site moment argument. -/

namespace RKCert.ReviewedNative

/-- Suppose the old integration identity and the two new identities hold on a
test and its multiple by `X - t`. Independence of the three derivative
functionals forces the new affine multiplier to vanish at the new clock.

In the polynomial application `v0 q`, `v1 q`, and `v2 q` are evaluations
of `q'` by the candidate seventh moment, the old sixth moment, and the
old sixth moment multiplied by `X`. The equations below only use scalar
values, so no assumptions on how the test family is indexed are needed. -/
public theorem seventhClock_of_momentIdentities
    {K ι : Type*} [Field K] {k t₀ t l β : K}
    {v0 v1 v2 oldVal newVal : ι → K}
    (hk : k ≠ 0)
    (indep : ∀ a b c : K,
      (∀ q, a * v0 q + b * v1 q + c * v2 q = 0) →
      a = 0 ∧ b = 0 ∧ c = 0)
    (oldRule : ∀ q, oldVal q = k * (v2 q - t₀ * v1 q))
    (newRule : ∀ q, newVal q = l * v0 q + β * v1 q)
    (shiftRule : ∀ q, oldVal q =
      l * (newVal q + v1 q) + β * (oldVal q + v2 q - t * v1 q)) :
    l = 0 ∧ β = k / (1 + k) ∧ t = t₀ := by
  have coeff := indep (l^2) (l * (1 + β) + k * (1 - β) * t₀ - β * t)
    (β - k * (1 - β)) (by
      intro q
      have eqn := shiftRule q
      rw [newRule q, oldRule q] at eqn
      linear_combination -eqn)
  obtain ⟨h0, h1, h2⟩ := coeff
  have hl : l = 0 := by
    have hh : l * l = 0 := by simpa [pow_two] using h0
    rcases mul_eq_zero.mp hh with h | h <;> exact h
  have hb : β * (1 + k) = k := by linear_combination h2
  have hβ : β ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hb
    exact hk hb.symm
  have hden : 1 + k ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hb
    exact hk hb.symm
  rw [hl] at h1
  have hclock : β * (t₀ - t) = 0 := by
    linear_combination h1 + t₀ * h2
  exact ⟨hl, (eq_div_iff hden).2 hb,
    (sub_eq_zero.mp ((mul_eq_zero.mp hclock).resolve_left hβ)).symm⟩

end RKCert.ReviewedNative
