module

public import RKCert.ReviewedNative.SDIRK8FixedSectionPackedTensor

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Section3
open Polynomial IntegerPolyRootReplay IntegerPolyRootReplay.Packing KroneckerSource SymmetricSource

set_option maxRecDepth 2048 in
theorem tensor_certificate : equalCheck (2^192) (tensorE coefficients) (.atom clockS)=true := by decide

theorem original_tensor_value {R : Type*} [CommRing R] (u : R) :
    tensorValue (3:R) (u+u) (u*u) coefficients=IntegerPolyRootReplay.eval clockS u := by
  simpa only [tensor_value,Packing.read] using eq_of_packed u tensor_certificate

theorem original_clock_poly {R : Type*} [CommRing R] :
    clockPoly (3:R)=IntegerPolyRootReplay.eval clockS (X:R[X]) := by
  unfold clockPoly
  rw [map_ofNat]
  exact original_tensor_value X

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Section3
