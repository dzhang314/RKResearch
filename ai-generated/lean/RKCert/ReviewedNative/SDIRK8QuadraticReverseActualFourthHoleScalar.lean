module

public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! At a genuine ordinary fourth hole the canceled mixed profile still
has a nonzero weighted discrepancy. These steps are independent of
ordering and numerical root isolations. -/

@[expose] public section
namespace RKCert.ReviewedNative.SDIRK8QuadraticReverseActualFourthHoleScalar

open scoped BigOperators
variable {R : Type*} [CommRing R]

/-- A genuinely weighted stage has zero amplitude exactly at a shared
value-zero of its original numerator pair under the paid read. -/
theorem originalSharedHole [IsDomain R] (b d μ h s t : R)
    (hb : b ≠ 0) (hd : d ≠ 0) (hμ : μ ≠ 0)
    (hread : b * h * d = μ * t) (hmix : s = t * h) :
    h = 0 ↔ t = 0 ∧ s = 0 := by
  constructor
  · intro hz
    have ht : t = 0 := by
      have hh : μ * t = 0 := by rw [← hread, hz, mul_zero, zero_mul]
      exact (mul_eq_zero.mp hh).resolve_left hμ
    exact ⟨ht, by simp [hmix, hz]⟩
  · rintro ⟨ht, _⟩
    rw [ht, mul_zero] at hread
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hread).resolve_right hd)).resolve_left hb

/-- The one actual ordinary discrepancy carries the complete nonzero
paid moment, so the canceled profile does not continue there. -/
theorem nonzeroPaidDiscrepancy {ι : Type*} [Fintype ι]
    (b s q h : ι → R) (j : ι) (e : R)
    (hj : h j = 0) (he : e ≠ 0)
    (hoff : ∀ i, i ≠ j → b i * (s i - q i * h i) = 0)
    (hsum : ∑ i, b i * (s i - q i * h i) = -e) :
    b j * s j = -e ∧ s j ≠ 0 := by
  classical
  have hsingle : (∑ i, b i * (s i - q i * h i)) =
      b j * (s j - q j * h j) :=
    Finset.sum_eq_single j (fun i _ hi => hoff i hi) (by simp)
  have hprod : b j * s j = -e := by
    simpa [hj] using hsingle.symm.trans hsum
  refine ⟨hprod, ?_⟩
  intro hz
  rw [hz, mul_zero] at hprod
  exact he (neg_eq_zero.mp hprod.symm)

/-- Factoring the true shared ordinary clock preserves the terminal
derivative equality without evaluating the divided amplitude at it. -/
theorem terminalDeflation [IsDomain R] (x c q k fx fc dx dc : R)
    (hx : x - q ≠ 0) (hc : c - q ≠ 0)
    (h : k * ((x - q) * fx) * ((c - q) * dc) =
         2 * ((c - q) * fc) * ((x - q) * dx)) :
    k * fx * dc = 2 * fc * dx := by
  have h0 : ((x - q) * (c - q)) * (k * fx * dc - 2 * fc * dx) = 0 := by
    calc
      _ = k * ((x - q) * fx) * ((c - q) * dc) -
          2 * ((c - q) * fc) * ((x - q) * dx) := by ring
      _ = 0 := sub_eq_zero.mpr h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero hx hc))

#print axioms originalSharedHole
#print axioms nonzeroPaidDiscrepancy
#print axioms terminalDeflation
end RKCert.ReviewedNative.SDIRK8QuadraticReverseActualFourthHoleScalar
