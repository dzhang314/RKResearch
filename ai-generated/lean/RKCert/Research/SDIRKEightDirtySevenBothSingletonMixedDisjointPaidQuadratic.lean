module

public import Mathlib.Tactic.Ring.Basic

/-! Scalar paid-quadratic coefficients, with the exact projection separate. -/

@[expose] public section
namespace RKCert.Research.SDIRKEightDirtySevenBothSingletonMixedDisjointPaidQuadratic

theorem arithmetic_measured_defect {R : Type*} [CommRing R]
    (u D chi : R) (h : D*chi=3*u-2) :
    D*(1+4*u-4*u^2+4*chi*u^2)=(1+4*u-4*u^2)*D+4*u^2*(3*u-2) := by
  calc
    D*(1+4*u-4*u^2+4*chi*u^2) =
        (1+4*u-4*u^2)*D+4*u^2*(D*chi) := by ring1
    _ = _ := by rw [h]

theorem measured_quadratic_det_factor {R : Type*} [CommRing R]
    (p q H e₁ e₂ : R) :
    p*(p-H)*(e₁*q+e₂*q^2)-q*(q-H)*(e₁*p+e₂*p^2) =
      p*q*(p-q)*(e₁+H*e₂) := by ring1

end RKCert.Research.SDIRKEightDirtySevenBothSingletonMixedDisjointPaidQuadratic
