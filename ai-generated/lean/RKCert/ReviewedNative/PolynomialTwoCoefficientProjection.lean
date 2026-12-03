module

public import RKCert.ReviewedNative.PolynomialBivariateProjection

@[expose] public section

/-! A linear relation obtained by an ideal combination of a common-root system. -/
namespace RKResearch.Certified.IntegerPolyRootReplay.Packing.Bivariate

def equalsLinear (base : ℕ) (p : Outer) (a b : Expr) : Bool :=
  match p with
  | [] => equalCheck base (.atom []) a && equalCheck base (.atom []) b
  | h::t => equalCheck base h a && equalsConstant base t b

theorem linear_value {K : Type*} [CommRing K] (g v : K) (p : Outer) {base : ℕ} {a b : Expr}
    (cert : equalsLinear base p a b = true) : value g v p = read g a + v * read g b := by
  cases p with
  | nil =>
    obtain ⟨c,d⟩ := Bool.and_eq_true_iff.mp cert
    have h : (0 : K) = read g a := eq_of_packed g c
    have j : (0 : K) = read g b := eq_of_packed g d
    rw [← h, ← j, mul_zero, add_zero]
    rfl
  | cons h t =>
    obtain ⟨c,d⟩ := Bool.and_eq_true_iff.mp cert
    rw [value,eq_of_packed g c,value_of_checked g v base t b d]

theorem linear_zero {ι K : Type*} [CommRing K] (g v : K) (rows : ι → Outer) (c : List (Multiple ι))
    (common : ∀ i,value g v (rows i) = 0) (a b : Expr) {base : ℕ}
    (cert : equalsLinear base (combine rows c) a b = true) : read g a + v * read g b = 0 :=
  (linear_value g v _ cert).symm.trans (combine_vanishes g v rows c common)

end RKResearch.Certified.IntegerPolyRootReplay.Packing.Bivariate
