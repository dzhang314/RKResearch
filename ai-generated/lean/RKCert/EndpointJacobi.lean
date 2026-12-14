module
public import RKCert.PolynomialEndpointMoments
public import RKCert.CauchyKnots
import RKCert.ReviewedNative.JacobiTwoKnot

@[expose] public section

/-! # Two-endpoint rigidity in every degree m ≥ 4

Both endpoint APIs use the same formal moments, definitionally. The
Jacobi argument lives in the tree-free ReviewedNative.JacobiTwoKnot.
-/
namespace RKCert.Endpoint
variable {K : Type*} [Field K] [CharZero K]
noncomputable section

/-- A degree-at-most-m polynomial satisfying m right-endpoint x-weighted moment
tests and three second-endpoint x(x-1)-weighted moment tests vanishes. This
strengthens the m−1 second-endpoint tests in the flat-band source. -/
theorem twoEndpointJacobi {m : ℕ} (hm : 4 ≤ m) (c : Fin (m+1) → K)
    (a : K) (ha : a ≠ 0) (ha1 : a ≠ 1)
    (first : ∀ k : Fin m, moment c 1 (k.val+1) = 0)
    (second : ∀ k : Fin 3, moment c a (k.val+2) = moment c a (k.val+1)) :
    c = 0 := by
  exact RKCert.ReviewedNative.TwoKnot.twoEndpointJacobi hm c a ha ha1 first second

end
end RKCert.Endpoint
