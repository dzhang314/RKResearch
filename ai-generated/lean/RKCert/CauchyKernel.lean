module

public import RKCert.TreeMoments
public import Mathlib.Tactic.FieldSimp
import RKCert.ReviewedNative.FiniteCauchy

@[expose] public section

/-! # Finite Cauchy matrices without a characteristic restriction

The legacy interface uses the shared polynomial-root proof. It requires
no real ordering, positivity, or tableau assumption.
-/
namespace RKCert.Paired

variable {K : Type*} [Field K]

/-- Mixed Cauchy moments detect every coefficient over a field. Only the stated
node differences and pole distances need be nonzero. -/
theorem cauchy_kernel {n : ℕ} (x y a : Fin n → K)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i + y j ≠ 0)
    (he : ∀ i, (∑ j : Fin n, a j / (x i + y j)) = 0) : ∀ j, a j = 0 := by
  exact RKResearch.Certified.Graded.cauchy_kernel x y a hx hy hxy he

end RKCert.Paired
