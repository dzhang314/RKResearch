module

public import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKCert.ReviewedNative.SDIRK8HoleSevenExceptionalArithmeticRear

/-- The two actual arithmetic-rear clocks give a quadratic tail factor. -/
theorem rearProduct {R : Type*} [CommRing R]
    (X x γ u c d : R) (hc : c = x-γ*u) (hd : d = x-2*γ*u) :
    (X-c)*(X-d) = (X-x)^2+3*γ*u*(X-x)+2*(γ*u)^2 := by
  rw [hc, hd]
  ring

/-- Cancel only the true penultimate-terminal gap in the independent
reverse terminal read. No value of the physical head polynomial is inverted. -/
theorem terminal {R : Type*} [CommRing R] [NoZeroDivisors R]
    (x γ u c d k n_c n_x : R) (hc : c = x-γ*u) (hd : d = x-2*γ*u)
    (hγ : γ ≠ 0) (hu : u ≠ 0) (h : k*n_c*(c-d)+n_x*(x-d)=0) :
    k*n_c+2*n_x=0 := by
  have hf : (γ*u)*(k*n_c+2*n_x)=0 := by
    rw [hc, hd] at h
    linear_combination h
  exact (mul_eq_zero.mp hf).resolve_left (mul_ne_zero hγ hu)

/-- A common zero of two padded quadratics annihilates their Sylvester
determinant even if either nominal leading coefficient vanishes. -/
theorem signedProjection {R : Type*} [CommRing R]
    (A B C D E F u : R) (h₀ : A+B*u+C*u^2=0) (h₁ : D+E*u+F*u^2=0) :
    (C*D-A*F)^2-(C*E-B*F)*(B*D-A*E)=0 := by
  have hA : A = -B*u-C*u^2 := by linear_combination h₀
  have hD : D = -E*u-F*u^2 := by linear_combination h₁
  rw [hA, hD]
  ring

end RKCert.ReviewedNative.SDIRK8HoleSevenExceptionalArithmeticRear
