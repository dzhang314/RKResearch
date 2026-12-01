module

public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section

/-! Lowest homogeneous blocks of genuine polynomial equations at normalized
local coordinates. Only a domain and a ring hom killing the nonzero scale
are required; there is no discrete-valuation, Hensel, RK, or finite-field
hypothesis. Degrees are carried by finite exponent tables. -/
namespace RKCert.Algebraic.ResidueLowestBlock

open scoped BigOperators

variable {R k ι τ : Type*} [CommRing R] [IsDomain R] [CommRing k] [Fintype ι]

/-- A monomial in all finitely many coordinates. -/
def monomial {S : Type*} [CommMonoid S] (e : ι → ℕ) (x : ι → S) : S :=
  ∏ i, x i ^ e i

/-- Actual evaluation of the finite degree-d block of P after mapping
coefficients to k; no low-degree hypothesis is built into the definition. -/
noncomputable def initialValue (ρ : R →+* k) (d : ℕ) (P : MvPolynomial ι R) (y : ι → k) : k :=
  ∑ e ∈ P.support, if (∑ i, e i) = d then ρ (P.coeff e) * monomial (fun i => e i) y else 0

omit [IsDomain R] in
theorem monomial_scale (δ : R) (e : ι → ℕ) (x : ι → R) :
    monomial e (fun i => δ*x i) = δ^(∑ i, e i) * monomial e x := by
  simp only [monomial, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- A root at a nonzero scale reducing to zero produces an actual zero
of the initial block. The only coefficient premise inspects the support
of the original polynomial, not merely its reduction. -/
theorem initialValue_eq_zero (ρ : R →+* k) {δ : R} (hδ : δ ≠ 0) (hρ : ρ δ = 0)
    (d : ℕ) (P : MvPolynomial ι R) (x : ι → R)
    (ord : ∀ e ∈ P.support, d ≤ ∑ i, e i)
    (hroot : P.eval (fun i => δ*x i) = 0) :
    initialValue ρ d P (fun i => ρ (x i)) = 0 := by
  classical
  let w : (ι →₀ ℕ) → ℕ := fun e => ∑ i, e i
  have scale : P.eval (fun i => δ*x i) =
      δ^d * ∑ e ∈ P.support, δ^(w e-d) * (P.coeff e * monomial (fun i => e i) x) := by
    rw [MvPolynomial.eval_eq', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    change P.coeff e * monomial (fun i => e i) (fun i => δ*x i) = _
    rw [monomial_scale]
    have de : d + (w e - d) = w e := Nat.add_sub_of_le (ord e he)
    have pw : δ^(w e) = δ^d * δ^(w e-d) := by rw [← pow_add, de]
    change P.coeff e * (δ^(w e) * _) = _
    rw [pw]
    ac_rfl
  rw [scale] at hroot
  have hz := (mul_eq_zero.mp hroot).resolve_left (pow_ne_zero d hδ)
  have hm := congrArg ρ hz
  simp only [map_sum, map_mul, map_pow, map_zero, hρ] at hm
  unfold initialValue
  calc
    _ = ∑ e ∈ P.support, (0:k)^(w e-d) * (ρ (P.coeff e) * ρ (monomial (fun i => e i) x)) := by
      apply Finset.sum_congr rfl
      intro e he
      by_cases h : w e = d
      · have h' : (∑ i, e i) = d := h
        simp [h', h, monomial]
      · have h' : (∑ i, e i) ≠ d := h
        have hd : d ≤ w e := ord e he
        have hn : w e - d ≠ 0 := by omega
        simp [h', zero_pow hn]
    _ = 0 := hm

/-- Empty common projective initial locus rules out a root with a
normalized coordinate equal to one, even over a ramified extension. -/
theorem no_normalized_common_root [Nontrivial k]
    (ρ : R →+* k) {δ : R} (hδ : δ ≠ 0) (hρ : ρ δ = 0)
    (P : τ → MvPolynomial ι R) (d : τ → ℕ)
    (ord : ∀ a e, e ∈ (P a).support → d a ≤ ∑ i, e i)
    (empty : ∀ y : ι → k, (∃ j, y j ≠ 0) → ¬ ∀ a, initialValue ρ (d a) (P a) y = 0)
    (x : ι → R) (norm : ∃ j, x j = 1) :
    ¬ ∀ a, (P a).eval (fun i => δ*x i) = 0 := by
  intro hz
  apply empty (fun i => ρ (x i))
  · obtain ⟨j,hj⟩ := norm
    exact ⟨j,by simp [hj]⟩
  · exact fun a => initialValue_eq_zero ρ hδ hρ (d a) (P a) x (ord a) (hz a)

end RKCert.Algebraic.ResidueLowestBlock
