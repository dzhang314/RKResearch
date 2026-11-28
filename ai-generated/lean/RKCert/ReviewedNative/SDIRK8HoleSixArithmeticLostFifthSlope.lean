module

public import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKCert.ReviewedNative.SDIRK8HoleSixArithmeticLostFifthSlope

/-- In the genuine lost-slope branch, the nonzero fifth clock pad
forces the actual fifth clock rather than its continued amplitude. -/
theorem lostSlopeClock {R : Type*} [CommRing R] [NoZeroDivisors R]
    (J η η₀ κ E s y t : R) (hJ : J = 0) (hκ : κ ≠ 0) (hE : E ≠ 0)
    (h : J*(η-η₀)+κ*E*(s+y-6-4*t)=0) : y = 6+4*t-s := by
  rw [hJ, zero_mul, zero_add] at h
  have he := (mul_eq_zero.mp h).resolve_left (mul_ne_zero hκ hE)
  linear_combination he

/-- The factored lost-slope equation retains both finite fourth-clock branches. -/
theorem lostSlopeBranches {R : Type*} [CommRing R] [NoZeroDivisors R]
    (s t m : R) (hm : m ≠ 0)
    (h : m*((s-2+2*t)*(17*s^2-(102+136*t)*s+237+380*t))=0) :
    s = 2-2*t ∨ 17*s^2-(102+136*t)*s+237+380*t=0 := by
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hm) with hu | hv
  · left
    linear_combination hu
  · exact Or.inr hv

/-- The Cramer numerators are exact multiples of the actual anchor determinant.
This is valid on the zero-determinant branch as well. -/
theorem anchoredNumerators {R : Type*} [CommRing R]
    (α β Lₐ Lᵦ Kₐ Kᵦ hₐ hᵦ : R)
    (ha : hₐ=α*Lₐ+β*Kₐ) (hb : hᵦ=α*Lᵦ+β*Kᵦ) :
    hₐ*Kᵦ-hᵦ*Kₐ=α*(Lₐ*Kᵦ-Lᵦ*Kₐ) ∧
    hᵦ*Lₐ-hₐ*Lᵦ=β*(Lₐ*Kᵦ-Lᵦ*Kₐ) := by
  rw [ha, hb]
  constructor <;> ring

/-- A nonzero fourth pad forces an actual nonzero alternative anchor. -/
theorem alternateAnchor {R : Type*} [CommRing R]
    (α β Lₐ Lₛ Kₐ Kₛ hₐ hₛ : R)
    (ha : hₐ=α*Lₐ+β*Kₐ) (hs : hₛ=α*Lₛ+β*Kₛ)
    (hpad : hₐ*Lₛ-hₛ*Lₐ ≠ 0) : Lₐ*Kₛ-Lₛ*Kₐ ≠ 0 := by
  intro hzero
  have hf : hₐ*Lₛ-hₛ*Lₐ = -β*(Lₐ*Kₛ-Lₛ*Kₐ) := by
    rw [ha, hs]
    ring
  apply hpad
  rw [hf, hzero, mul_zero]

/-- Homogenize the literal sixth recurrence, already paid at actual h₆=0.
The rational moments have a uniform denominator twelve. -/
theorem literalSixthZeroAmplitude {R : Type*} [CommRing R]
    (γ Y r Δ RA RT L D P₀ P₁ P₂ P₃ : R) (hr : r=γ*Y)
    (h : 12*Δ*RA*L =
      D*(12*P₀*(Y-1)+P₁*(6*Y^2-12*Y)+P₂*(4*Y^3-12*Y^2))+
      P₃*(D*(3*Y^4-12*Y^3)+12*RT*L)) :
    12*γ^4*Δ*RA*L-
      D*(12*P₀*γ^3*(r-γ)+P₁*γ^2*(6*r^2-12*γ*r)+
        P₂*γ*(4*r^3-12*γ*r^2))-
      P₃*(D*(3*r^4-12*γ*r^3)+12*RT*L*γ^4)=0 := by
  rw [hr]
  linear_combination γ^4*h

end RKCert.ReviewedNative.SDIRK8HoleSixArithmeticLostFifthSlope
