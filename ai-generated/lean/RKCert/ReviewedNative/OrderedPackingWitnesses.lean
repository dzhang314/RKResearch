module

public import RKCert.ReviewedNative.FormalIntervalTransfer
public import RKCert.ReviewedNative.UnitPolynomialSpacingReal
import Mathlib.Data.Rat.Cast.Lemmas

@[expose] public section

namespace RKCert.ReviewedNative.FiniteGaussianNodalLift

section Casts

variable (K : Type*) [Field K] [CharZero K]

private theorem castEnd (n : ℕ) :
    ((64/(n : ℚ)^2 : ℚ) : K) = 64/(n : K)^2 := by
  rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow, Rat.cast_natCast]

private theorem castRight (n : ℕ) :
    ((1-64/(n : ℚ)^2 : ℚ) : K) = 1-64/(n : K)^2 := by
  rw [Rat.cast_sub, Rat.cast_one, castEnd]

private theorem castScale (s : ℚ) :
    ((2*s : ℚ) : K) = 2*(s : K) := by
  rw [Rat.cast_mul, Rat.cast_ofNat]

private theorem castSeed (h : ℚ) (n : ℕ) :
    ((h+8/(n : ℚ) : ℚ) : K) = (h : K)+8/(n : K) := by
  rw [Rat.cast_add, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast]

end Casts

private theorem realizeBin (K : Type*) [Field K] [CharZero K]
    (n : ℕ) (V : K → K → Prop)
    (transfer : ∀ l r : ℚ, RootBins n (l : ℝ) (r : ℝ) → V (l : K) (r : K))
    (l r : ℚ) {a b : ℝ} {x y : K}
    (h : RootBins n a b) (la : (l : ℝ) = a) (rb : (r : ℝ) = b)
    (lx : (l : K) = x) (ry : (r : K) = y) : V x y := by
  rw [← lx, ← ry]
  apply transfer l r
  rwa [la, rb]

/-- Keep the four rational bin casts independent of the positivity
certificate transported from the common real roots. -/
theorem packingWitnesses_for (K : Type*) [Field K] [CharZero K]
    (V : K → K → Prop) {n : ℕ} (hn : 512 ≤ n)
    (transfer : ∀ l r : ℚ, RootBins n (l : ℝ) (r : ℝ) → V (l : K) (r : K)) :
    V 0 (64/(n : K)^2) ∧ V (1-64/(n : K)^2) 1 ∧
    (∀ s : ℚ, 1/(n : ℚ) ≤ s → 2*s ≤ 1 → V (s : K) (2*(s : K))) ∧
    (∀ h : ℚ, 0 ≤ h → h+8/(n : ℚ) ≤ 1 → V (h : K) ((h : K)+8/(n : K))) := by
  obtain ⟨left, right⟩ := rootBins_ends (K := ℝ) hn
  refine ⟨realizeBin K n V transfer 0 (64/(n : ℚ)^2) left Rat.cast_zero (castEnd ℝ n)
      Rat.cast_zero (castEnd K n),
    realizeBin K n V transfer (1-64/(n : ℚ)^2) 1 right (castRight ℝ n) Rat.cast_one
      (castRight K n) Rat.cast_one, ?_, ?_⟩
  · intro s lo hi
    have a := (Rat.cast_le (K := ℝ)).mpr lo
    have b := (Rat.cast_le (K := ℝ)).mpr hi
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] at a
    rw [castScale, Rat.cast_one] at b
    exact realizeBin K n V transfer s (2*s) (rootBins_scale (K := ℝ) hn a b)
      rfl (castScale ℝ s) rfl (castScale K s)
  · intro h lo hi
    have a : 0 ≤ (h : ℝ) := Rat.cast_nonneg.mpr lo
    have b := (Rat.cast_le (K := ℝ)).mpr hi
    rw [castSeed, Rat.cast_one] at b
    have np : 0 < n := lt_of_lt_of_le (by decide : 0 < 512) hn
    exact realizeBin K n V transfer h (h+8/(n : ℚ)) (rootBins_seed (K := ℝ) np a b)
      rfl (castSeed ℝ h n) rfl (castSeed K h n)

/-- A complete packing interface for every ordered coefficient field.
The adjustable locations are rational; no embedding into the reals,
density assumption, or bound on quadrature nodes is needed. -/
theorem packingWitnesses (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (hn : 512 ≤ n) :
    IntervalWitness (n-2) (0 : K) (64/(n : K)^2) ∧
    IntervalWitness (n-2) (1-64/(n : K)^2) 1 ∧
    (∀ s : ℚ, 1/(n : ℚ) ≤ s → 2*s ≤ 1 →
      IntervalWitness (n-2) (s : K) (2*(s : K))) ∧
    (∀ h : ℚ, 0 ≤ h → h+8/(n : ℚ) ≤ 1 →
      IntervalWitness (n-2) (h : K) ((h : K)+8/(n : K))) := by
  exact packingWitnesses_for K (IntervalWitness (n-2)) hn (fun l r bins =>
    IntervalWitness.transfer (K := K) (L := ℝ) (d := n-2) (l := l) (r := r)
      (UnitPolynomialSpacing.exists_real_interval_square (n := n) bins))

end RKCert.ReviewedNative.FiniteGaussianNodalLift
