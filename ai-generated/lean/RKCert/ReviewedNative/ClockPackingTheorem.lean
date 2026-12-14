module

public import RKCert.ReviewedNative.ClockPackingPositive
import RKCert.ReviewedNative.OrderedPackingWitnesses
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace RKResearch.Certified.Graded

open RKResearch
open scoped Matrix
open RKResearch.Certified.FiniteLanePacking
open RKCert.ReviewedNative.FiniteGaussianNodalLift

private theorem scale_cast (K : Type*) [Field K] [CharZero K] (j : ℕ) :
    ((scaleClock j : ℚ) : K) = scaleClock j := by
  simp only [scaleClock, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]

private theorem seed_cast (K : Type*) [Field K] [CharZero K] (N i : ℕ) :
    ((seedLeft N i : ℚ) : K) = seedLeft N i := by
  simp only [seedLeft, laneLeft, Rat.cast_add, Rat.cast_div, Rat.cast_mul,
    Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast]

/-- The normalized grid only adjusts rational scale and seed endpoints;
the witness relation itself is independent of these casts. -/
theorem packingGridWitnesses_for (K : Type*) [Field K] [CharZero K]
    (V : K → K → Prop) {N J : ℕ} (groups : 8^J ≤ N)
    (scale : ∀ s : ℚ, 1/(N : ℚ) ≤ s → 2*s ≤ 1 → V (s : K) (2*(s : K)))
    (seed : ∀ h : ℚ, 0 ≤ h → h+8/(N : ℚ) ≤ 1 → V (h : K) ((h : K)+8/(N : K))) :
    (∀ j : Fin (J+1), 0 < j.val → V (scaleClock j.val : K) (2*scaleClock j.val)) ∧
    (∀ s : Fin (N/64), V (seedLeft N s.val : K) (seedRight N s.val)) := by
  have groupW (j : Fin (J+1)) (hj : 0 < j.val) :
      V (scaleClock j.val : K) (2*scaleClock j.val) := by
    obtain ⟨lo,hi⟩ := scaleClock_bounds (K := ℚ) groups j
    have w := scale (scaleClock j.val : ℚ) lo (hi hj)
    rw [scale_cast K] at w
    exact w
  have seedW (s : Fin (N/64)) :
      V (seedLeft N s.val : K) (seedRight N s.val) := by
    have w := seed (seedLeft N s.val : ℚ) (by unfold seedLeft laneLeft; positivity)
      (seedRight_le_one (K := ℚ) s)
    rw [seed_cast K] at w
    exact w
  exact ⟨groupW, seedW⟩

variable {ι K : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A : Matrix ι ι K} {b : ι → K} {p N T J : ℕ}

/-- Degree and depth are independently selectable. No triangularity,
strict signs, distinct clocks, or Archimedean hypothesis is needed. -/
theorem nonnegative_clock_count
    (ho : HasOrder p A b) (hb : ∀ i, 0 ≤ b i) (hA : ∀ i j, 0 ≤ A i j)
    (big : 512 ≤ N) (groups : 8^J ≤ N) (pay : 4*N+T+N/2 ≤ p+1) :
    T*((J+1)*(N/64))*(N/2+1) ≤ Fintype.card ι := by
  classical
  obtain ⟨left,right,scale,seed⟩ := packingWitnesses K (n := N) big
  obtain ⟨groupW,seedW⟩ :=
    packingGridWitnesses_for K (IntervalWitness (N-2)) groups scale seed
  exact nonnegative_clock_count_of_witnesses (N := N) (T := T) (J := J)
    ho hb hA big groups pay left right groupW seedW

/-- For example take N=⌊p/6⌋ and the largest J with 8^J ≤ N. -/
theorem nonnegative_clock_count_six
    (ho : HasOrder p A b) (hb : ∀ i, 0 ≤ b i) (hA : ∀ i j, 0 ≤ A i j)
    (big : 512 ≤ N) (groups : 8^J ≤ N) (pay : 6*N ≤ p) :
    (2*N+1-N/2)*((J+1)*(N/64))*(N/2+1) ≤ Fintype.card ι :=
  nonnegative_clock_count (N := N) (T := 2*N+1-N/2) (J := J) ho hb hA big groups (by omega)

end RKResearch.Certified.Graded
