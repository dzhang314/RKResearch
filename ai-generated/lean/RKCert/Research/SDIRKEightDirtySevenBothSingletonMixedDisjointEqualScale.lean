module

public import Mathlib.Tactic.Ring.Basic

/-! Scalar centered-quotient identities for the mixed-disjoint equal-scale chart. -/

@[expose] public section
namespace RKCert.Research.SDIRKEightDirtySevenBothSingletonMixedDisjointEqualScale

theorem centered_cubic_quotient_coefficients {R : Type*} [CommRing R]
    (x sigma alpha beta ell d eta : R) :
    (x^3 - ell*x) - sigma*x*(x^4-alpha*x^2+beta) +
      sigma*x*(x^2-d^2)*(x^2-eta) =
        x^3*(1+sigma*alpha-sigma*(d^2+eta)) +
          x*(sigma*d^2*eta-ell-sigma*beta) := by
  ring1

theorem two_unshared_reads {R : Type*} [CommRing R]
    (X₁ X₂ U₁ U₂ B : R) (h₁ : X₁ = B * U₁) (h₂ : X₂ = B * U₂) :
    X₁ * U₂ - X₂ * U₁ = 0 := by
  rw [h₁, h₂]
  ring1

end RKCert.Research.SDIRKEightDirtySevenBothSingletonMixedDisjointEqualScale
