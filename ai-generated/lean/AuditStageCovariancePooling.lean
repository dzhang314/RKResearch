module

public import RKCert.ReviewedNative.StageCovariancePooling

public section

open RKResearch RKResearch.FiniteRootedTree RKResearch.Certified.StageCovariance
open scoped Matrix

namespace AuditStageCovariancePooling

/-- Four-peer budget: through-four shared grades, through-six affine
grades, and unchanged scalar reads through order twelve. This checks the
bank of hypotheses, not their independent physical-chart derivation. -/
theorem order_twelve_fin19 {R : Type*} [CommRing R]
    (A B S : Matrix (Fin 19) (Fin 19) R)
    (one : S *ᵥ (1 : Fin 19 → R) = 1) (intertwine : B * S = S * A)
    (edited : Fin 19 → Prop) (a : R)
    (fixed : ∀ i, ¬ edited i → ∀ x : Fin 19 → R, (S *ᵥ x) i = x i)
    (clock : ∀ i, edited i → (B *ᵥ (1 : Fin 19 → R)) i = a)
    (coupled : ∀ i j, S i j ≠ 0 →
      (B *ᵥ (1 : Fin 19 → R)) i = (A *ᵥ (1 : Fin 19 → R)) j)
    (cancel : Function.Injective (fun x : Fin 19 → R => x ᵥ* S))
    (flat : ∀ u : FiniteRootedTree, (u.order : ℕ) ≤ 5 →
      ∀ i, SupportConstant S i (Φ u A))
    (z : Fin 19 → R) (slope : FiniteRootedTree → R)
    (affine : ∀ u : FiniteRootedTree, (u.order : ℕ) ≤ 7 →
      ∀ i, edited i → ∀ j k, S i j ≠ 0 → S i k ≠ 0 →
        Φ u A j - Φ u A k = slope u * (z j - z k))
    (w b : Fin 19 → R) (pair : w ᵥ* S = b)
    (adjoint : b ᵥ* A = b - b * (A *ᵥ (1 : Fin 19 → R)))
    (mean : ∀ i, w i * (S *ᵥ z) i = 0) (second : b ⬝ᵥ (z * z) = 0)
    (t : FiniteRootedTree) (ht : (t.order : ℕ) ≤ 12) :
    w ⬝ᵥ Φ t B = b ⬝ᵥ Φ t A :=
  elementaryWeight_eq_pooled_sameClock (d := 5) (by decide)
    one intertwine edited a fixed clock coupled cancel flat z slope affine
    w b pair adjoint mean second t ht

end AuditStageCovariancePooling

#print axioms RKResearch.Certified.StageCovariance.elementaryWeight_eq_pooled_sameClock
#print axioms AuditStageCovariancePooling.order_twelve_fin19
