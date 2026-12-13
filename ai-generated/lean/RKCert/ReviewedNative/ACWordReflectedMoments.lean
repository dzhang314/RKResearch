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

end RKResearch.Certified.Graded
