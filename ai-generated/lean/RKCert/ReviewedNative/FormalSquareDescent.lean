module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring

@[expose] public section

/-! A positive direction of a formal square form descends through
an ordered field embedding. No density or real closure is necessary. -/
namespace RKCert.ReviewedNative.FormalSquareDescent

open Polynomial

variable {K L : Type*} [Field K] [Field L]

private theorem lin (I : K[X] →ₗ[K] K) (a : K) (P : K[X]) :
    I (C a * P) = a * I P := by
  simpa only [smul_eq_C_mul, smul_eq_mul] using I.map_smul a P

private theorem pair (I : K[X] →ₗ[K] K) (P Q : K[X]) (x y : K) :
    I ((C x * P + C y * Q)^2) = x^2 * I (P^2) + 2*x*y*I (P*Q) + y^2*I (Q^2) := by
  have e : (C x * P + C y * Q)^2 =
      C (x^2)*P^2 + C (2*x*y)*(P*Q) + C (y^2)*Q^2 := by
    simp only [C_mul, map_ofNat, map_pow]
    ring
  rw [e, map_add, map_add, lin, lin, lin]

variable [LinearOrder K] [IsStrictOrderedRing K]
  [LinearOrder L] [IsStrictOrderedRing L]

/-- An isotropic vector for a nonpositive form lies in its radical. -/
private theorem radical {I : K[X] →ₗ[K] K} {d : ℕ}
    (neg : ∀ P : K[X], P.natDegree ≤ d → I (P^2) ≤ 0)
    {P Q : K[X]} (pd : P.natDegree ≤ d) (qd : Q.natDegree ≤ d) (z : I (P^2) = 0) :
    I (P*Q) = 0 := by
  by_contra nz
  let x := 1 - I (Q^2)
  let y := 2 * I (P*Q)
  have h := neg (C x * P + C y * Q) (natDegree_add_le_of_degree_le
    ((natDegree_C_mul_le _ _).trans pd) ((natDegree_C_mul_le _ _).trans qd))
  rw [pair, z] at h
  have e : x^2*0 + 2*x*y*I (P*Q) + y^2*I (Q^2) = y^2 := by
    dsimp only [x, y]
    ring
  rw [e] at h
  exact (not_lt_of_ge h) (sq_pos_of_ne_zero (mul_ne_zero two_ne_zero nz))

/-- Eliminate one generator at a time. The transformed generators still
have base-field coefficients and still fit in the same degree budget. -/
private theorem nonpos_sum {I : K[X] →ₗ[K] K} {J : L[X] →ₗ[L] L} {d : ℕ}
    (e : K →+* L) (ord : StrictMono e) (comm : ∀ P : K[X], J (P.map e) = e (I P))
    (neg : ∀ P : K[X], P.natDegree ≤ d → I (P^2) ≤ 0)
    {ι : Type*} (c : ι → L) (s : Finset ι) (p : ι → K[X])
    (deg : ∀ i ∈ s, (p i).natDegree ≤ d) :
    J ((∑ i ∈ s, C (c i) * (p i).map e)^2) ≤ 0 := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert i s hi ih =>
    have di := deg i (Finset.mem_insert_self _ _)
    have ds (j) (hj : j ∈ s) := deg j (Finset.mem_insert_of_mem hj)
    let U := (p i).map e
    let S := ∑ j ∈ s, C (c j) * (p j).map e
    have a : J (U^2) = e (I ((p i)^2)) := by
      simpa only [U, pow_two, Polynomial.map_mul] using comm (p i * p i)
    have b : J (U*S) = ∑ j ∈ s, c j * e (I (p i * p j)) := by
      dsimp only [S]
      rw [Finset.mul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [show U * (C (c j) * (p j).map e) = C (c j) * ((p i * p j).map e) by
        simp only [U, Polynomial.map_mul]; ring, lin, comm]
    have expand : J ((C (c i)*U + S)^2) =
        (c i)^2 * J (U^2) + 2*c i*J (U*S) + J (S^2) := by
      simpa using pair J U S (c i) 1
    rw [Finset.sum_insert hi]
    change J ((C (c i)*U + S)^2) ≤ 0
    by_cases z : J (U^2) = 0
    · have z0 : I ((p i)^2) = 0 := ord.injective (by rw [← a, z, map_zero])
      have bz : J (U*S) = 0 := by
        rw [b]
        exact Finset.sum_eq_zero fun j hj => by rw [radical neg di (ds j hj) z0, map_zero, mul_zero]
      rw [expand, z, bz, mul_zero, mul_zero, zero_add, zero_add]
      exact ih p ds
    let q := fun j => C (-(I (p i * p j))) * p i + C (I ((p i)^2)) * p j
    have dq (j) (hj : j ∈ s) : (q j).natDegree ≤ d :=
      natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans di)
        ((natDegree_C_mul_le _ _).trans (ds j hj))
    have pack : (∑ j ∈ s, C (c j) * (q j).map e) =
        C (-J (U*S)) * U + C (J (U^2)) * S := by
      rw [b, a, ← Finset.sum_neg_distrib, map_sum, Finset.sum_mul]
      dsimp only [S]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [q, U, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_neg, map_C, map_neg, C_mul]
      ring
    have aux := ih q dq
    rw [pack] at aux
    have an : J (U^2) ≤ 0 := by
      rw [a]
      simpa only [map_zero] using ord.monotone (neg _ di)
    refine nonpos_of_mul_nonpos_right ?_ (sq_pos_of_ne_zero z)
    calc
      _ = J ((C (-J (U*S))*U + C (J (U^2))*S)^2) +
          J (U^2)*(c i*J (U^2)+J (U*S))^2 := by rw [expand, pair]; ring
      _ ≤ 0 := add_nonpos aux (mul_nonpos_of_nonpos_of_nonneg an (sq_nonneg _))

/-- Any strict positive square witness over an ordered extension
already exists over the base field, with no increase in degree. -/
theorem exists_positive_square_of_map
    {I : K[X] →ₗ[K] K} {J : L[X] →ₗ[L] L} (e : K →+* L) (ord : StrictMono e)
    (comm : ∀ P : K[X], J (P.map e) = e (I P)) {d : ℕ} {F : L[X]}
    (deg : F.natDegree ≤ d) (pos : 0 < J (F^2)) :
    ∃ P : K[X], P.natDegree ≤ d ∧ 0 < I (P^2) := by
  by_contra no
  have neg (P : K[X]) (h : P.natDegree ≤ d) : I (P^2) ≤ 0 :=
    le_of_not_gt fun hp => no ⟨P,h,hp⟩
  have h := nonpos_sum e ord comm neg F.coeff F.support (fun i => X^i)
    (fun i hi => by rw [natDegree_X_pow]; exact (le_natDegree_of_mem_supp i hi).trans deg)
  simp only [Polynomial.map_pow, map_X, ← F.as_sum_support_C_mul_X_pow] at h
  exact (not_lt_of_ge h) pos

end RKCert.ReviewedNative.FormalSquareDescent
