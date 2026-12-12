module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1PackingChecks

@[expose] public section

/-! The original exact center-one tensor and raw-gate factors.
The two integral packing checks and the historical H₁ coefficients
are already certified separately. This identity does not identify
a residue minor, force a cubic root, or exclude a punctured lift. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
open RegularClock
open RegularClock.KroneckerSource (tensorValue)
open VerticalCenter2Model (rawGate)
open VerticalCenter2Cross (baseOpening cleanBase clean_base_opening)
open IntegerPolyRootReplay.QuadraticAffine

theorem center_one_tensor_factor {R : Type*} [CommRing R] (f : Base→+*R) (g : R) :
    (7:R)*tensorValue g (f baseOpening+1) (f baseOpening) SymmetricSource.coefficients=
      centerOneCubic (f baseOpening) g*semRead f g actualH1 :=
  center_one_tensor_factor_of_checks f g actualH1
    center_one_real_packing_checked center_one_imag_packing_checked

theorem raw_gate_center_one_factor {R : Type*} [CommRing R] (f : Base→+*R) (g : R) :
    rawGate g (f baseOpening) 1=(2:R)^46*7^3*g^6*
      (centerOneCubic (f baseOpening) g*semRead f g actualH1) :=
  raw_gate_center_one_factor_of_checks f g actualH1
    center_one_real_packing_checked center_one_imag_packing_checked

/-- Exact specialization at V=1 for a clean opening variable.
This transports the positive prefactor without dividing by 7. -/
theorem raw_gate_center_one_clean_factor {R : Type*} [CommRing R] (g u : R)
    (clean : u^2=1+2*u) :
    rawGate g u 1=(2:R)^46*7^3*g^6*
      (centerOneCubic u g*semRead (cleanBase u clean) g actualH1) := by
  simpa only [clean_base_opening] using raw_gate_center_one_factor (cleanBase u clean) g

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
