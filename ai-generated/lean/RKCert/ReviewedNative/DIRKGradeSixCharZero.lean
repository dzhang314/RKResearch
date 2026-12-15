module

public import RKCert.ReviewedNative.DIRKGradeSixJoin
import RKCert.DirkGradeSix
import RKCert.ReviewedOrderBridge

@[expose] public section

namespace RKCert.ReviewedOrderBridge

open RKResearch.Certified.Graded

/-- The normalized tree columns, and hence the homogeneous defects, are
identical under the existing tree/order bridge. -/
private theorem normTree_toReviewed {R : Type*} [CommRing R] {s : ℕ}
    (A : Matrix (Fin s) (Fin s) R) (t : Tree) :
    normTree A (toReviewed t) = Paired.normTree A t := by
  change (((toReviewed t).forestFactorial : ℕ) : R) • RKResearch.Φ (toReviewed t) A =
    (t.childDensityProduct : R) • RKCert.stageWeight A t
  rw [forestFactorial_toReviewed, phi_toReviewed]

private theorem zeroSpace_eq {R : Type*} [CommRing R] {s : ℕ}
    (A : Matrix (Fin s) (Fin s) R) (n : ℕ) :
    zeroSpace A n = Paired.zeroSpace A n := by
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨t, u, he, ht, rfl⟩
    have ord (v : RKResearch.FiniteRootedTree) : (ofReviewed v).order = (v.order : ℕ) := by
      rw [← order_toReviewed, toReviewed_ofReviewed]
    have expr (v : RKResearch.FiniteRootedTree) : normTree A v = Paired.normTree A (ofReviewed v) := by
      rw [← normTree_toReviewed, toReviewed_ofReviewed]
    rw [expr t, expr u]
    exact Paired.normDiff_mem A _ _ (by simp only [ord, he]) (by simpa only [ord] using ht)
  · rintro _ ⟨t, u, he, ht, rfl⟩
    rw [← normTree_toReviewed A t, ← normTree_toReviewed A u]
    have same : (toReviewed t).order = (toReviewed u).order :=
      Subtype.ext (((order_toReviewed t).trans he).trans (order_toReviewed u).symm)
    exact normDiff_mem A _ _ same (by rwa [order_toReviewed])

end RKCert.ReviewedOrderBridge

namespace RKResearch.Certified.Graded

open RKResearch Module Reverse

variable {K : Type*} [Field K] [CharZero K] {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

theorem dirk_grade_six_surplus_charZero (ha : A.IsLowerTriangular) (ho : HasOrder p A b)
    (pay : 8 ≤ p) :
    finrank K (zeroSpace A 3) + 4 ≤ finrank K (zeroSpace A 6) := by
  rw [RKCert.ReviewedOrderBridge.zeroSpace_eq A 3, RKCert.ReviewedOrderBridge.zeroSpace_eq A 6]
  exact RKCert.Paired.dirk_grade_six_surplus (fun _ _ lt => ha lt)
    ((RKCert.ReviewedOrderBridge.hasOrder_iff A b p).mp ho) pay

/-- No width fourteen at ordinary order twelve over a characteristic-zero
field, stated directly on the reviewed native tableau. -/
theorem dirk_order_twelve_charZero_field (ha : A.IsLowerTriangular) (ho : HasOrder 12 A b) :
    15 ≤ s :=
  dirk_order_twelve_of_grade_six ha ho (dirk_grade_six_surplus_charZero ha ho (by decide))

end RKResearch.Certified.Graded
