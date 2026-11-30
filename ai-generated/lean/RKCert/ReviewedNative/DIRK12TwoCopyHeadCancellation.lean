module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! Division-free scalar gates for the nonsymmetric two-copy DIRK12 search.
The analytic proof identifying these scalars with the paid integrals
and row directions of the actual architecture is separate. -/

@[expose] public section

namespace RKResearch.Certified.DIRK12TwoCopyHeadCancellation

theorem product_of_residual_reads {R : Type*} [CommRing R]
    (a b n₀ n₁ n₂ : R) (h : n₂ - (a + b) * n₁ + (a * b) * n₀ = 0) :
    (n₁ - a * n₀) * (n₁ - b * n₀) = -(n₀ * n₂ - n₁ ^ 2) := by
  calc
    (n₁ - a * n₀) * (n₁ - b * n₀) =
        -(n₀ * n₂ - n₁ ^ 2) + n₀ * (n₂ - (a + b) * n₁ + (a * b) * n₀) := by ring
    _ = _ := by rw [h, mul_zero, add_zero]

theorem cross_of_residual_reads {R : Type*} [CommRing R]
    (a b n₀ n₁ m₀ m₁ : R) :
    (m₁ - a * m₀) * (n₁ - b * n₀) - (m₁ - b * m₀) * (n₁ - a * n₀)
      = (b - a) * (m₀ * n₁ - m₁ * n₀) := by ring

theorem normalized_compensation {K : Type*} [Field K]
    (a b n₀ n₁ n₂ m₀ m₁ : K) (hab : b - a ≠ 0)
    (ha : n₁ - a * n₀ ≠ 0) (hb : n₁ - b * n₀ ≠ 0)
    (h : n₂ - (a + b) * n₁ + (a * b) * n₀ = 0) :
    (-6) * ((m₁ - a * m₀) / (n₁ - a * n₀) -
      (m₁ - b * m₀) / (n₁ - b * n₀)) / (b - a)
      = 6 * (m₀ * n₁ - m₁ * n₀) / (n₀ * n₂ - n₁ ^ 2) := by
  have hh : n₀ * n₂ - n₁ ^ 2 ≠ 0 := by
    intro hzero
    have hp := product_of_residual_reads a b n₀ n₁ n₂ h
    rw [hzero, neg_zero] at hp
    exact (mul_ne_zero ha hb) hp
  have hp := product_of_residual_reads a b n₀ n₁ n₂ h
  have hc := cross_of_residual_reads a b n₀ n₁ m₀ m₁
  rw [div_sub_div _ _ ha hb, mul_comm (n₁ - a * n₀) (m₁ - b * m₀), hc, hp]
  field_simp [hh, hab]

theorem monic_quadratic_from_two_moments {K : Type*} [Field K]
    (s p n₀ n₁ n₂ n₃ : K) (hH : n₀ * n₂ - n₁ ^ 2 ≠ 0)
    (h0 : n₂ - s * n₁ + p * n₀ = 0)
    (h1 : n₃ - s * n₂ + p * n₁ = 0) :
    s = (n₀ * n₃ - n₁ * n₂) / (n₀ * n₂ - n₁ ^ 2) ∧
    p = (n₁ * n₃ - n₂ ^ 2) / (n₀ * n₂ - n₁ ^ 2) := by
  constructor
  · apply (eq_div_iff hH).2
    calc
      s * (n₀ * n₂ - n₁ ^ 2) = n₀ * n₃ - n₁ * n₂ +
        n₁ * (n₂ - s * n₁ + p * n₀) - n₀ * (n₃ - s * n₂ + p * n₁) := by ring
      _ = _ := by rw [h0, h1, mul_zero, mul_zero, add_zero, sub_zero]
  · apply (eq_div_iff hH).2
    calc
      p * (n₀ * n₂ - n₁ ^ 2) = n₁ * n₃ - n₂ ^ 2 +
        n₂ * (n₂ - s * n₁ + p * n₀) - n₁ * (n₃ - s * n₂ + p * n₁) := by ring
      _ = _ := by rw [h0, h1, mul_zero, mul_zero, add_zero, sub_zero]

theorem head_reciprocals {K : Type*} [Field K]
    (a b c m₁ m₂ : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : (a * b + a * c + b * c) * m₂ - a * b * c * m₁ = 0) :
    (1 / a + 1 / b + 1 / c) * m₂ = m₁ := by
  field_simp
  linear_combination h

theorem head_top_cancellation {R : Type*} [CommRing R]
    (e₁ e₂ e₃ L t₁ t₂ t₃ t₄ : R)
    (h2 : e₂ = e₃ * L) (h3 : t₃ = 0) (h4 : t₄ = 0) :
    t₄ - e₁ * t₃ + e₂ * t₂ - e₃ * t₁ = e₃ * (L * t₂ - t₁) := by
  rw [h2, h3, h4]
  ring

theorem two_column_cut {R : Type*} [CommRing R]
    (u₀ u₁ v₀ v₁ : R) :
    u₁ * v₀ - u₀ * v₁ = -(u₀ * v₁ - u₁ * v₀) := by ring

end RKResearch.Certified.DIRK12TwoCopyHeadCancellation
