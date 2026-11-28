module

public import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKCert.ReviewedNative.SDIRK8AffineQuinticSilentEightLostTailSlope

/-- The necessary padded resultant of the actual linear and quadratic
pole equations, valid even when either leading coefficient drops. -/
theorem affineQuadraticResultant {R : Type*} [CommRing R]
    (r a₀ a₁ b₀ b₁ b₂ : R)
    (ha : a₀+a₁*r=0) (hb : b₀+b₁*r+b₂*r^2=0) :
    a₁^2*b₀-a₀*a₁*b₁+a₀^2*b₂=0 := by
  have h : a₀= -a₁*r := by linear_combination ha
  rw [h]
  linear_combination a₁^2*hb

/-- The genuine fourth equation fixes a homogeneous profile without
dividing any residue of the fourth coefficient. -/
theorem fourthProfile {R : Type*} [CommRing R]
    (q₀ q₁ β S₀ J : R) (h : q₀+β*q₁=0) :
    q₁*(S₀+β*J)=q₁*S₀-q₀*J := by
  linear_combination J*h

/-- Normalize the two groups of terms in the true five-peg Laplace
expansion; the same lemma licenses cancellation at a prospective
Vandermonde collision when both guards are units there. -/
theorem normalizedLaplace {R : Type*} [CommRing R] [NoZeroDivisors R]
    (q x U V : R) (hq : q≠0) (hx : x≠0)
    (h : q^2*x^2*U+q^3*x*V=0) : x*U+q*V=0 := by
  have z : (q^2*x)*(x*U+q*V)=0 := by linear_combination h
  exact (mul_eq_zero.mp z).resolve_left (mul_ne_zero (pow_ne_zero _ hq) hx)

end RKCert.ReviewedNative.SDIRK8AffineQuinticSilentEightLostTailSlope
