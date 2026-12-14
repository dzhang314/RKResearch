module

public import RKCert.ReviewedNative.ClockPackingPositive
import RKCert.ReviewedNative.OrderedPackingWitnesses
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace RKResearch.Certified.Graded

open RKResearch
open scoped Matrix
open RKResearch.Certified.FiniteLanePacking
open RKCert.ReviewedNative.FiniteGaussianNodalLift

private theorem scale_bounds {J N : ℕ} (groups : 8^J ≤ N)
    (j : Fin (J+1)) (hj : 0 < j.val) :
    1/(N : ℚ) ≤ scaleClock j.val ∧ 2*(scaleClock j.val : ℚ) ≤ 1 := by
  have hi : (8 : ℚ)^J ≤ (N : ℚ) := by exact_mod_cast groups
  have h : (scaleClock j.val : ℚ) ≤ 1/8 := by
    simpa only [scaleClock, pow_one] using
      (one_div_pow_le_one_div_pow_of_le (a := (8 : ℚ)) (by norm_num)
        (show 1 ≤ j.val by omega))
  exact ⟨one_div_le_one_div_of_le (pow_pos (by norm_num : (0 : ℚ) < 8) _)
    ((pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ j.isLt)).trans hi),
    by linarith only [h]⟩

private theorem seed_bounds {N : ℕ} (big : 512 ≤ N) (s : Fin (N/64)) :
    0 ≤ (seedLeft N s.val : ℚ) ∧ (seedLeft N s.val : ℚ)+8/(N : ℚ) ≤ 1 := by
  have np : 0 < (N : ℚ) := by exact_mod_cast (show 0 < N by omega)
  have ticks : (s.val+1)*64 ≤ N :=
    (Nat.mul_le_mul_right 64 (Nat.succ_le_of_lt s.isLt)).trans (Nat.div_mul_le_self N 64)
  have ticks' : ((s.val : ℚ)+1)*64 ≤ (N : ℚ) := by exact_mod_cast ticks
  have q : (40*(s.val : ℚ)+40)/(N : ℚ) ≤ 5/8 :=
    (div_le_iff₀ np).mpr (by linarith only [ticks'])
  unfold seedLeft laneLeft
  constructor
  · positivity
  · calc
      _ = 1/4 + (40*(s.val : ℚ)+40)/(N : ℚ) := by ring
      _ ≤ 1 := by linarith only [q]

private theorem scale_cast (K : Type*) [Field K] [CharZero K] (j : ℕ) :
    ((scaleClock j : ℚ) : K) = scaleClock j := by
  simp only [scaleClock, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]

private theorem seed_cast (K : Type*) [Field K] [CharZero K] (N i : ℕ) :
    ((seedLeft N i : ℚ) : K) = seedLeft N i := by
  simp only [seedLeft, laneLeft, Rat.cast_add, Rat.cast_div, Rat.cast_mul,
    Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast]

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
  have groupW (j : Fin (J+1)) (hj : 0 < j.val) :
      IntervalWitness (N-2) (scaleClock j.val : K) (2*scaleClock j.val) := by
    obtain ⟨lo,hi⟩ := scale_bounds groups j hj
    have w := scale (scaleClock j.val : ℚ) lo hi
    rw [scale_cast K] at w
    exact w
  have seedW (s : Fin (N/64)) :
      IntervalWitness (N-2) (seedLeft N s.val : K) (seedRight N s.val) := by
    obtain ⟨lo,hi⟩ := seed_bounds big s
    have w := seed (seedLeft N s.val : ℚ) lo hi
    rw [seed_cast K] at w
    exact w
  exact nonnegative_clock_count_of_witnesses (N := N) (T := T) (J := J)
    ho hb hA big groups pay left right groupW seedW

/-- For example take N=⌊p/6⌋ and the largest J with 8^J ≤ N. -/
theorem nonnegative_clock_count_six
    (ho : HasOrder p A b) (hb : ∀ i, 0 ≤ b i) (hA : ∀ i j, 0 ≤ A i j)
    (big : 512 ≤ N) (groups : 8^J ≤ N) (pay : 6*N ≤ p) :
    (2*N+1-N/2)*((J+1)*(N/64))*(N/2+1) ≤ Fintype.card ι :=
  nonnegative_clock_count (N := N) (T := 2*N+1-N/2) (J := J) ho hb hA big groups (by omega)

end RKResearch.Certified.Graded
