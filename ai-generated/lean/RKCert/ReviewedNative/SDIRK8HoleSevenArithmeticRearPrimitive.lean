module

public import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKCert.ReviewedNative.SDIRK8HoleSevenArithmeticRearPrimitive

/-- Exact common gap padding for the actual ordinary arithmetic ratio
interpolant. No ratio denominator has been inverted. -/
theorem paddedInterpolant {R : Type*} [CommRing R] (T u : R) :
    let k := 1+2*u-u^2;
    let H := -2+u+4*u^2-u^3;
    let J := 2+3*u-12*u^2+4*u^3;
    -H*(T-1-u)*(T-1-2*u) + 2*k*H*(T-1)*(T-1-2*u)
        + k*J*(T-1)*(T-1-u) =
      -2*u^2*(2*u^2*(u-1)-2*u*(u-2)*(2*u-1)*T+(u-2)*(u-1)^2*T^2) := by
  dsimp
  ring

/-- Clear the normalized primitive using the physical reflected hole \(\rho\).
The coefficients p0,p1,p2 may specialize or vanish without changing the cut. -/
theorem physicalPrimitive {R : Type*} [CommRing R] (p₀ p₁ p₂ γ ρ ξ : R)
    (hρ : ρ=γ*ξ)
    (h : 6*p₀*(ξ-1)+3*p₁*(ξ^2-2*ξ)+2*p₂*(ξ^3-3*ξ^2)=0) :
    6*p₀*γ^2*(ρ-γ)+3*p₁*γ*(ρ^2-2*γ*ρ)+2*p₂*(ρ^3-3*γ*ρ^2)=0 := by
  rw [hρ]
  linear_combination γ^3*h

/-- Cancel only the true physical terminal gap, not a residue factor or a
value of the nonhole head. -/
theorem terminalGap {R : Type*} [CommRing R] [NoZeroDivisors R]
    (x c d γ u k N_c N_x : R)
    (hc : c=x-γ*u) (hd : d=x-2*γ*u) (hγ : γ ≠ 0) (hu : u ≠ 0)
    (h : k*N_c*(c-d)+N_x*(x-d)=0) : k*N_c+2*N_x=0 := by
  have h' : (γ*u)*(k*N_c+2*N_x)=0 := by
    rw [hc, hd] at h
    linear_combination h
  exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero hγ hu)

end RKCert.ReviewedNative.SDIRK8HoleSevenArithmeticRearPrimitive
