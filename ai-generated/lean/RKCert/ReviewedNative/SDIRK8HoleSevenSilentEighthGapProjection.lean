module

public import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKCert.ReviewedNative.SDIRK8HoleSevenSilentEighthGapProjection

/-- The paid normalized primitive becomes a fraction-free physical gap. -/
theorem physicalGap {R : Type*} [CommRing R] (r γ ξ u : R)
    (hξ : 1-r=γ*ξ)
    (h : 3*(ξ^2-4*ξ+2)*u=2*(ξ^3-6*ξ^2+9*ξ-3)) :
    (3*((1-r)^2-4*γ*(1-r)+2*γ^2))*(γ*u)
        = 2*((1-r)^3-6*γ*(1-r)^2+9*γ^2*(1-r)-3*γ^3) := by
  rw [hξ]
  linear_combination γ^3*h

/-- Homogeneous substitution into the true quartic, with no inversion of the
slope or any assumption that a residue degree has been preserved. -/
theorem homogeneousQuartic {R : Type*} [CommRing R] (p₀ p₁ p₂ p₃ p₄ L N v : R)
    (h : L*v=N) (hp : p₀+p₁*v+p₂*v^2+p₃*v^3+p₄*v^4=0) :
    p₀*L^4+p₁*N*L^3+p₂*N^2*L^2+p₃*N^3*L+p₄*N^4=0 := by
  rw [← h]
  linear_combination L^4*hp

/-- Two true signed rows vanish on the same physical clock only if their
homogeneous determinant vanishes, including zero pivot cases. -/
theorem signedDeterminant {R : Type*} [CommRing R] (p q u v w : R)
    (hp : p*w+q=0) (hu : u*w+v=0) : p*v-u*q=0 := by
  linear_combination p*hu-u*hp

end RKCert.ReviewedNative.SDIRK8HoleSevenSilentEighthGapProjection
