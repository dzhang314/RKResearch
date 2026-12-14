module

public import RKCert.ReviewedNative.ConcaveClockPacking
public import RKCert.ReviewedNative.TwoClockDonorAlgebra
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace RKResearch.Certified.Graded

open RKResearch Polynomial
open RKCert.ReviewedNative.FiniteGaussianNodalLift RKCert.ReviewedNative.UnitBetaSquareMass

variable {ι K : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A : Matrix ι ι K} {b : ι → K} {S : Finset ι} {W : K[X]}
variable {p m N J u v : ℕ}

/-- The finite-sum part of the two-clock theorem, without assuming
a localization witness at any parent. -/
noncomputable def twoClockPaidAdvance (ho : HasOrder p A b)
    (s : Finset (ℕ × ℕ)) (coeff : ℕ × ℕ → K)
    (stepDegree : ∀ ab ∈ s, ab.1+ab.2 ≤ u) (sliceDegree : ∀ ab ∈ s, ab.2 ≤ v)
    (Wd : W.natDegree ≤ m) (initial : ∀ i, 0 ≤ b i * W.eval (nodes A i))
    (initial_off : ∀ i ∉ S, b i * W.eval (nodes A i) = 0)
    (initial_mass : 0 < weighted mass W (intervalFactor 0 1))
    (links : ∀ i ∈ S, ∀ j, 0 ≤ twoClockAdvance A s coeff i j)
    (cut : ∀ i ∈ S, ∀ j ∉ S, twoClockAdvance A s coeff i j = 0) :
    SupportedPaidAdvance A b S p m u v where
  W := W
  Wd := Wd
  E := twoClockAdvance A s coeff
  D := twoClockSlice A s coeff
  Dd := twoClockSlice_degree_of_target s coeff sliceDegree
  entry := twoClockAdvance_apply s coeff
  raise := fun _ h => twoClockAdvance_zeroSpace ho s coeff stepDegree h
  initial := initial
  initial_off := initial_off
  initial_mass := initial_mass
  links := links
  cut := cut

private theorem overshoot_comp_witness {d : ℕ} {l r : K} {i : ι}
    (w : ThreeBetaIntervalWitness d l r) (cp : 0 < nodes A i) :
    ∃ Q : K[X], Q.natDegree ≤ d ∧
      0 < weighted mass ((C (nodes A i)-X).comp (C (nodes A i)*X))
        (intervalFactor l r * Q^2) := by
  have eq : (C (nodes A i)-X).comp (C (nodes A i)*X) =
      C (0:K)*X + C (nodes A i)*(1-X) + C (0:K)*(X*(1-X)) := by
    simp only [sub_comp, C_comp, X_comp, C_0, zero_mul, zero_add, add_zero]
    ring
  rw [eq]
  exact w.positive_combination le_rfl cp.le le_rfl (Or.inr (Or.inl cp))

/-- Negative taps to overshooting clocks are compatible with the same
two-root grid; neither the sign nor the amount is determined by the
target clock alone. -/
theorem overshoot_clock_count
    (ho : HasOrder p A b) (Wd : W.natDegree ≤ m)
    (initial : ∀ i, 0 ≤ b i * W.eval (nodes A i))
    (initial_off : ∀ i ∉ S, b i * W.eval (nodes A i) = 0)
    (initial_mass : 0 < weighted mass W (intervalFactor 0 1))
    (links : ∀ i ∈ S, ∀ j, 0 ≤ A i j * (nodes A i-nodes A j))
    (cut : ∀ i ∈ S, ∀ j ∉ S, A i j * (nodes A i-nodes A j) = 0)
    (big : 512 ≤ N) (groups : 8^J ≤ N) (pay : m+8*N+3 ≤ p) :
    (2*N+1-N/2)*((J+1)*(N/64))*(N/2+1) ≤ S.card := by
  let M : SupportedPaidAdvance A b S p m 1 1 :=
    { W := W
      Wd := Wd
      E := overshootAdvance A
      D := fun i => C (nodes A i)-X
      Dd := fun i => (natDegree_sub_le (C (nodes A i)) X).trans (by simp [natDegree_C])
      entry := fun i j => by
        rw [overshootAdvance_apply, eval_sub, eval_C, eval_X]
      raise := fun _ h => overshootAdvance_zeroSpace ho h
      initial := initial
      initial_off := initial_off
      initial_mass := initial_mass
      links := fun i hi j => by simpa only [overshootAdvance_apply] using links i hi j
      cut := fun i hi j hj => by simpa only [overshootAdvance_apply] using cut i hi j hj }
  have paid := concave_packing_donor_budget (N := N) (q := 1)
    (k := (2*N+1-N/2)+N/2) (by omega) (by omega) (by omega : m+(6+2*1)*N+3*1 ≤ p)
  refine supported_clock_count_threeBeta (T := 2*N+1-N/2) (N := N) (J := J)
    ho M big groups paid ?_
  intro i _ cp _ l r witness
  exact overshoot_comp_witness (A := A) (i := i) witness cp

end RKResearch.Certified.Graded
