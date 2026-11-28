module

public import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKCert.ReviewedNative.SDIRK8HoleSixArithmeticSilentEighthPair

/-- The paid degrees 5, 6, 7 on the two actual ordinary nonhead nodes
give a Hankel determinant, without ordering or positivity. -/
theorem hankelPair {R : Type*} [CommRing R] (p q x z : R) :
    (p+q)*(p*x^2+q*z^2)-(p*x+q*z)^2=p*q*(x-z)^2 := by
  ring

theorem hankelUnit {R : Type*} [CommRing R] [NoZeroDivisors R]
    (p q x z : R) (hp : p≠0) (hq : q≠0) (hgap : x-z≠0) :
    (p+q)*(p*x^2+q*z^2)-(p*x+q*z)^2≠0 := by
  rw [hankelPair]
  exact mul_ne_zero (mul_ne_zero hp hq) (pow_ne_zero 2 hgap)

/-- Two paid signed rows recover the unordered missing quadratic by
fraction-free Cramer equations. -/
theorem clearedQuadratic {R : Type*} [CommRing R]
    (J₀ J₁ J₂ h Z u₀ u₁ : R)
    (h₀ : J₀*u₀+J₁*u₁=-J₂)
    (h₁ : h*J₁*u₀+h*J₂*u₁=Z) :
    h*(J₀*J₂-J₁^2)*u₀=-h*J₂^2-J₁*Z ∧
    h*(J₀*J₂-J₁^2)*u₁=J₀*Z+h*J₁*J₂ := by
  constructor
  · linear_combination h*J₂*h₀-J₁*h₁
  · linear_combination J₀*h₁-h*J₁*h₀

/-- All three signed rows vanish on the actual (u₀,u₁,1), so the
augmented determinant vanishes even if a pivot drops on reduction. -/
theorem signedAugmentedDet {R : Type*} [CommRing R]
    (a b c d e f g h i u v : R)
    (h₀ : a*u+b*v+c=0) (h₁ : d*u+e*v+f=0) (h₂ : g*u+h*v+i=0) :
    a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)=0 := by
  linear_combination (d*h-e*g)*h₀+(b*g-a*h)*h₁+(a*e-b*d)*h₂

def det3 {R : Type*} [CommRing R] (a b c d e f g h i : R) :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

/-- The quadrature mass correction is rank one. Terms containing two
of its rows cancel in the signed determinant. -/
theorem rankOneMass {R : Type*} [CommRing R]
    (a b c d e f g h i A B u v w x y z : R) :
    det3 (A*a-B*u*x) (A*b-B*u*y) (A*c-B*u*z)
         (A*d-B*v*x) (A*e-B*v*y) (A*f-B*v*z)
         (A*g-B*w*x) (A*h-B*w*y) (A*i-B*w*z) =
    A^2*(A*det3 a b c d e f g h i-
        B*(u*det3 x y z d e f g h i+
           v*det3 a b c x y z g h i+
           w*det3 a b c d e f x y z)) := by
  simp only [det3]
  ring

end RKCert.ReviewedNative.SDIRK8HoleSixArithmeticSilentEighthPair
