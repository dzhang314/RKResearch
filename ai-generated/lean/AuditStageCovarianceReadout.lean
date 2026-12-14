module

public import RKCert.ReviewedNative.StageCovarianceReadout

public section

open RKResearch RKResearch.FiniteRootedTree RKResearch.Certified.StageCovariance
open scoped Matrix

namespace AuditStageCovarianceReadout

/-- The size-four conclusion includes the overlapping `d = 1` window.
The source and target stage counts here differ. -/
theorem weighted_order_four {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (B : Matrix (Fin 3) (Fin 3) R)
    (S : Matrix (Fin 3) (Fin 2) R) (one : S *ᵥ (1 : Fin 2 → R) = 1)
    (h : B * S = S * A)
    (flat : ∀ u : FiniteRootedTree, (u.order : ℕ) ≤ 1 →
      ∀ i, SupportConstant S i (Φ u A))
    (w : Fin 3 → R) (b : Fin 2 → R) (pair : w ᵥ* S = b)
    (fresh : ∀ u v : FiniteRootedTree,
      1 < (u.order : ℕ) → 1 < (v.order : ℕ) →
      (u.order : ℕ) + (v.order : ℕ) ≤ 5 →
      w ⬝ᵥ gamma S (Φ u A) (Φ v A) = 0)
    (propagate : ∀ u v : FiniteRootedTree,
      (u.order : ℕ) = 2 → (v.order : ℕ) = 2 →
      w ⬝ᵥ (B *ᵥ gamma S (Φ u A) (Φ v A)) = 0 ∧
      w ⬝ᵥ ((B *ᵥ (1 : Fin 3 → R)) * gamma S (Φ u A) (Φ v A)) = 0)
    (t : FiniteRootedTree) (ht : (t.order : ℕ) ≤ 4) :
    w ⬝ᵥ Φ t B = b ⬝ᵥ Φ t A :=
  elementaryWeight_eq_two_grade_readout (d := 1) (by decide) one h flat
    w b pair fresh propagate t ht

end AuditStageCovarianceReadout

#print axioms RKResearch.Certified.StageCovariance.elementaryWeight_eq_two_grade_readout
#print axioms AuditStageCovarianceReadout.weighted_order_four
