module

public import RKCert.ReviewedNative.SDIRK8RegularOtherScaleArithmetic
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker
open RegularClock.FrontClock.Split337

theorem odd_columns_read {R : Type*} [CommRing R] [Nontrivial R] (g u : R) :
    tensorRead u g oddColumns=tensorRead g u oddData := by
  have h := of_check u g odd_columns_checked
  rwa [tensorCircuit_read,swapCircuit_read,tensorCircuit_read] at h

variable {K : Type*} [Field K]

theorem odd_scale_guard_read (u : K) :
    IntegerPolyRootReplay.eval oddScaleGuardData u=(u-1)^2*(u-2)^2*Opening.cubic u := by
  simp only [oddScaleGuardData,IntegerPolyRootReplay.eval,Int.cast_neg,Int.cast_ofNat,
    mul_zero,add_zero,Opening.cubic]
  ring

/-- The only removed factors are the two paid opening separations and
the paid third forward defect factor. -/
theorem regular_axis_zero (g u : K)
    (even : tensorRead g u evenData=0) (odd : tensorRead g u oddData=0)
    (h₁ : u-1≠0) (h₂ : u-2≠0) (hχ : Opening.cubic u≠0) :
    IntegerPolyRootReplay.eval oddScaleRootData u=0 := by
  have h := of_check u g odd_projection_checked
  change Kronecker.value u g (tensorCircuit oddEvenMultipliers)*
      Kronecker.value u g (tensorCircuit evenColumns)+
    Kronecker.value u g (tensorCircuit oddOddMultipliers)*
      Kronecker.value u g (tensorCircuit oddColumns)=
    IntegerPolyRootReplay.eval oddScaleGuardData u*IntegerPolyRootReplay.eval oddScaleRootData u at h
  simp only [tensorCircuit_read,evenColumns_read,odd_columns_read,even,odd,mul_zero,add_zero,
    odd_scale_guard_read] at h
  exact (mul_eq_zero.mp h.symm).resolve_left
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h₁) (pow_ne_zero 2 h₂)) hχ)

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
