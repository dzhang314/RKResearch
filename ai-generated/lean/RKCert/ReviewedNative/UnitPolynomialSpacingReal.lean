module

public import RKCert.ReviewedNative.UnitPackingBins
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

namespace RKCert.ReviewedNative.UnitPolynomialSpacing

open Polynomial

/-- Completeness is used here only. No analytic derivatives. -/
theorem downIVT_real : DownIVT ℝ := by
  intro P a b ab pa pb
  have hit : (0 : ℝ) ∈ P.eval '' Set.Icc a b :=
    intermediate_value_Icc' ab.le P.continuous.continuousOn ⟨pb.le, pa.le⟩
  obtain ⟨x, hx, px⟩ := hit
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_, px⟩
  · intro h
    exact pa.ne' (h.symm ▸ px)
  · intro h
    exact pb.ne (h ▸ px)

/-- A real witness for any two comparison bins, ready for exact quadrature. -/
theorem exists_real_interval_square {n : ℕ} {l r : ℝ}
    (h : FiniteGaussianNodalLift.RootBins n l r) :
    ∃ Q : ℝ[X], Q.natDegree ≤ n-2 ∧
      0 < UnitBetaSquareMass.mass (FiniteGaussianNodalLift.intervalFactor l r * Q^2) :=
  h.witness downIVT_real

end RKCert.ReviewedNative.UnitPolynomialSpacing
