module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningClockLiteralSlice

@[expose] public section

/-! One widest literal zero-center slice. These scalar checks
are converted to exact characteristic-zero coefficients by the
generic signed-prefix theorem. The physical ingress is separate. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LightClock
open IntegerPolyRootReplay.QuadraticAffine Polynomial

def pilotRadix : ℕ := 2^192

def pilotBoundary : Base :=
  ⟨39296588282808106533977881313280000000,27786884048330083302898453708800000000⟩

theorem pilot_bound : centeredBound opening 0 1 0 pilotRadix pilotBoundary=true := by decide

theorem pilot_re : centeredRe opening 0 1 0 pilotRadix 12 pilotBoundary=true := by decide

theorem pilot_im : centeredIm opening 0 1 0 pilotRadix 12 pilotBoundary=true := by decide

theorem pilot_exact_prefix :
    (∀n<12,(centeredSlicePolynomial opening 0 1 0).coeff n=0)∧
      (centeredSlicePolynomial opening 0 1 0).coeff 12=pilotBoundary := by
  have h:=literal_slice_prefix opening 0 1 0 pilotRadix 12 pilotBoundary
    pilot_bound pilot_re pilot_im
  constructor
  · intro n hn
    simpa only [ite_eq_right (Nat.ne_of_lt hn)] using h n (by omega)
  · have ht := h 12 (by omega)
    rw [ite_eq_left (show (12:ℕ)=12 from rfl)] at ht
    exact ht

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LightClock
