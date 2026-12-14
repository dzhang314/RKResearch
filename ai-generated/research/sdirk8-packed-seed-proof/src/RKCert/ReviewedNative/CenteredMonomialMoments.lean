module

public import RKCert.ReviewedNative.CenteredAffineEvenMoments
public import Mathlib.Algebra.MonoidAlgebra.Defs

public section

/-! Centered reads on full finitely supported monomial coefficients.
The power law here is ordinary convolution on natural exponents, with no
truncation, clock aliasing, or selector-polynomial quotient. -/
namespace RKResearch.Certified.CenteredMoments

open scoped BigOperators

@[instance_reducible] private noncomputable def monomialAlgebra (K : Type*) [CommRing K] :
    Algebra K (AddMonoidAlgebra K ℕ) where
  smul r q := r • q
  algebraMap := AddMonoidAlgebra.singleZeroRingHom
  commutes' _ _ := mul_comm _ _
  smul_def' r q := by
    apply AddMonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro j
    change (r • q).coeff j = (AddMonoidAlgebra.single 0 r * q).coeff j
    rw [AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_single_zero_mul, smul_eq_mul]

/-- The scaled raw read needs only the ten coefficients of degrees 0 to 9. -/
@[expose] noncomputable def finiteMonomialRead {K : Type*} [CommSemiring K]
    (z : K) (q : AddMonoidAlgebra K ℕ) : K :=
  ∑ j : Fin 10, ((2520 / (j.val + 1) : Nat) : K) * z ^ j.val * q.coeff j.val

theorem finiteMonomialRead_pow {K : Type*} [CommSemiring K] (z : K) (j : Fin 10) :
    finiteMonomialRead z ((AddMonoidAlgebra.single (1 : ℕ) (1 : K)) ^ j.val) =
      ((2520 / (j.val + 1) : Nat) : K) * z ^ j.val := by
  rw [finiteMonomialRead, AddMonoidAlgebra.single_pow, Nat.nsmul_eq_mul, mul_one, one_pow,
    AddMonoidAlgebra.coeff_single, Finset.sum_eq_single j]
  · rw [Finsupp.single_eq_same, mul_one]
  · intro i _ hi
    have hn : j.val ≠ i.val := fun h => hi (Fin.ext h.symm)
    rw [Finsupp.single_apply, ite_eq_right hn, mul_zero]
  · simp

theorem finiteMonomialRead_affine_even {K : Type*} [CommRing K]
    (z t : K) (f : Fin 5 → K) :
    let x := AddMonoidAlgebra.single (1 : ℕ) (1 : K)
    let u := (2 : K) • x - AddMonoidAlgebra.single 0 z
    finiteMonomialRead z
        ((u + AddMonoidAlgebra.single 0 t) * (∑ k : Fin 5, f k • u ^ (2 * k.val))) =
      8 * t * (∑ k : Fin 5, ((315 / (2 * k.val + 1) : Nat) : K) * f k * z ^ (2 * k.val)) := by
  let _ : Algebra K (AddMonoidAlgebra K ℕ) := monomialAlgebra K
  let L : AddMonoidAlgebra K ℕ →ₗ[K] K :=
    { toFun := finiteMonomialRead z
      map_add' p q := by
        simp only [finiteMonomialRead, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          mul_add, Finset.sum_add_distrib]
      map_smul' a q := by
        change finiteMonomialRead z (a • q) = a * finiteMonomialRead z q
        simp only [finiteMonomialRead,
          Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        exact mul_left_comm _ _ _ }
  exact cleared_centered_affine_even_power L (AddMonoidAlgebra.single (1 : ℕ) (1 : K))
    z t (finiteMonomialRead_pow z) f

end RKResearch.Certified.CenteredMoments
