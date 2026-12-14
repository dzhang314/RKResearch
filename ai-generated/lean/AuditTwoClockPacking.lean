module

import RKCert.ReviewedNative.TwoClockClockPacking
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

open RKResearch RKResearch.Certified.Graded Polynomial
open RKCert.ReviewedNative.FiniteGaussianNodalLift RKCert.ReviewedNative.UnitBetaSquareMass

example {ι K : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : Matrix ι ι K} {b : ι → K} {S : Finset ι} {W : K[X]} {m : ℕ}
    (ho : HasOrder (m+4099) A b) (Wd : W.natDegree ≤ m)
    (initial : ∀ i, 0 ≤ b i * W.eval (nodes A i))
    (off : ∀ i ∉ S, b i * W.eval (nodes A i) = 0)
    (mass : 0 < weighted mass W (intervalFactor 0 1))
    (links : ∀ i ∈ S, ∀ j, 0 ≤ A i j * (nodes A i - nodes A j))
    (cut : ∀ i ∈ S, ∀ j ∉ S, A i j * (nodes A i - nodes A j) = 0) :
    6324256 ≤ S.card := by
  exact overshoot_clock_count (N := 512) (J := 3) ho Wd initial off mass links cut
    (by decide) (by decide) (by omega)

#print axioms overshoot_clock_count
