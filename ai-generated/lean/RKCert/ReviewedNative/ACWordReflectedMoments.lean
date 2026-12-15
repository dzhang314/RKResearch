module

public import RKCert.ReviewedNative.ACWordSeparation
public import RKCert.ReviewedNative.ReflectedMoments

import Lean.Elab.Tactic.Omega

public section

/-! # Reflected seed pairing from A,C word order alone -/
namespace RKResearch.Certified.Graded

open RKResearch FiniteRootedTree
open scoped FiniteRootedTree Matrix

variable {ι R : Type*} [Fintype ι] [CommRing R]
    {A : Matrix ι ι R} {b : ι → R} {p : ℕ}

/-- A paid reflected seed annihilates the actual, unscaled word column.
Only the word, its extension and their ordinary clock probes are paid. -/
theorem HasACWordOrder.reflectedStageRow_Φ (h : HasACWordOrder p A b)
    {t : FiniteRootedTree} (ht : ACWordTree t) (k : ℕ)
    (pay : (t.order : ℕ)+k+1 ≤ p) :
    row (reflectedStageRow A b k) (Φ t A) = 0 := by
  have hn := reflectedStageRow_normTree_of_probes (A:=A) (b:=b) t k
    (fun m hm => h.probe_normTree (k:=m) ht (by omega))
    (fun m hm => h.probe_normTree (k:=m) (ACWordTree.primitive ht) (by
      simp only [order, PNat.add_coe, PNat.one_coe]
      omega))
  have hf : IsUnit (((t.factorial : ℕ) : R)) := IsUnit.of_mul_eq_one _ (h t ht (by omega))
  rw [factorial, PNat.mul_coe, Nat.cast_mul] at hf
  rw [normTree, map_smul, smul_eq_mul] at hn
  apply (isUnit_of_mul_isUnit_right hf).mul_left_cancel
  rwa [mul_zero]

/-- Quadrature in powers of the reflected clock follows from the paid A,C words. -/
theorem HasACWordOrder.reflected_power_mass (h : HasACWordOrder p A b)
    (r : ℕ) (hr : r < p) :
    ((r+1 : ℕ) : R) * reflectedProbe A b 0 r 1 = 1 := by
  induction r with
  | zero => simpa [probe, row_apply, dotProduct] using h.hasQuadratureOrder 0 hr
  | succ r ih =>
    have old := ih (by omega)
    have z := h.reflectedStageRow_Φ ACWordTree.leaf r (by
      change 1+r+1 ≤ p
      omega)
    change row (reflectedStageRow A b r) 1 = 0 at z
    rw [reflectedStageRow_pair] at z
    have step := reflectedProbe_succ_right A b 0 r 1
    have eq : reflectedProbe A b 1 r 1 = reflectedProbe A b 0 r (mat A 1) := by
      simp only [reflectedProbe, row_apply, dotProduct, pow_one, pow_zero, Pi.one_apply, mul_one]
      apply Finset.sum_congr rfl
      intro i _
      change b i * nodes A i * _ = _ * nodes A i
      ac_rfl
    rw [eq] at step
    simp only [Nat.cast_add, Nat.cast_one] at old z ⊢
    linear_combination old - z + ((r:R)+1) * step

end RKResearch.Certified.Graded
