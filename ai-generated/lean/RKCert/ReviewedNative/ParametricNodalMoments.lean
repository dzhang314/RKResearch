module

public import RKCert.ReviewedNative.UnitBetaSquareMass
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # The scalar polynomial of a moment of a partly fixed hull

Each actual free clock occurs at most linearly. A coefficient
indexed by a subset of the labels is one specific fixed-hull moment.
This only uses an algebraic functional, so the coefficient argument
also applies to finite paid fields once their moment is supplied.
-/

namespace RKResearch.Certified.ParametricNodalMoments

open Polynomial
open scoped Polynomial

variable {σ K : Type*} [DecidableEq σ] [Field K]

/-- Indicator exponents of the chosen clock labels. -/
noncomputable def squarefreeExponent (s : Finset σ) : σ →₀ ℕ :=
  Finsupp.indicator s fun _ _ => 1

private theorem squarefreeExponent_support (s : Finset σ) : (squarefreeExponent s).support = s := by
  ext i
  by_cases m : i ∈ s <;> simp [squarefreeExponent, Finsupp.mem_support_iff, m]

private theorem squarefreeExponent_injective : Function.Injective (squarefreeExponent (σ:=σ)) := by
  intro s t eq
  have e := congrArg Finsupp.support eq
  simpa only [squarefreeExponent_support] using e

/-- The moment of a fixed polynomial times the nodal product of
the free, independently named clock labels. -/
noncomputable def hullMoment (I : K[X] →ₗ[K] K) (F : K[X]) (free : Finset σ) :
    MvPolynomial σ K :=
  ∑ t ∈ free.powerset, MvPolynomial.monomial (squarefreeExponent t)
    ((-1 : K)^t.card * I (F * X^(free.card-t.card)))

private theorem eval_squarefreeExponent (x : σ → K) (s : Finset σ) (d : K) :
    MvPolynomial.eval x (MvPolynomial.monomial (squarefreeExponent s) d) =
      d * ∏ i ∈ s, x i := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod, squarefreeExponent_support]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp [squarefreeExponent, Finsupp.indicator_of_mem hi]

private theorem nodal_sum_powerset (free : Finset σ) (x : σ → K) :
    Lagrange.nodal free x = ∑ t ∈ free.powerset,
      C ((-1:K)^t.card * ∏ i ∈ t, x i) * X^(free.card-t.card) := by
  calc
    _ = ∏ i ∈ free, (C (-x i)+X) := by
      simp only [Lagrange.nodal_eq, map_neg]
      apply Finset.prod_congr rfl
      intro i _
      rw [add_comm, sub_eq_add_neg]
    _ = _ := by
      rw [Finset.prod_add]
      apply Finset.sum_congr rfl
      intro t ht
      rw [← map_prod, Finset.prod_neg, Finset.prod_const,
        Finset.card_sdiff_of_subset (Finset.mem_powerset.mp ht)]

/-- Evaluation at any actual clock tuple gives its literal algebraic
moment. No distinctness or order assumptions enter this equality. -/
theorem hullMoment_eval (I : K[X] →ₗ[K] K) (F : K[X]) (free : Finset σ) (x : σ → K) :
    MvPolynomial.eval x (hullMoment I F free) = I (F * Lagrange.nodal free x) := by
  rw [hullMoment, map_sum, nodal_sum_powerset, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [eval_squarefreeExponent]
  have move : F * (C ((-1:K)^t.card * ∏ i ∈ t, x i) * X^(free.card-t.card)) =
      ((-1:K)^t.card * ∏ i ∈ t, x i) • (F * X^(free.card-t.card)) := by
    rw [Polynomial.smul_eq_C_mul]
    ring
  rw [move, map_smul, smul_eq_mul]
  ring

/-- This literal chosen coefficient is precisely the fixed-hull
shifted moment, times the sign of the selected variable set. -/
theorem hullMoment_coeff (I : K[X] →ₗ[K] K) (F : K[X]) (free t : Finset σ)
    (part : t ⊆ free) :
    (hullMoment I F free).coeff (squarefreeExponent t) =
      (-1 : K)^t.card * I (F * X^(free.card-t.card)) := by
  rw [hullMoment, MvPolynomial.coeff_sum, Finset.sum_eq_single t]
  · simp
  · intro u _ hu
    have diff : squarefreeExponent u ≠ squarefreeExponent t := fun e => hu (squarefreeExponent_injective e)
    simp [diff]
  · intro bad
    exact (bad (Finset.mem_powerset.mpr part)).elim

/-- Each free clock costs one degree, and absent labels cost zero.
This is the bound needed when several lifts share a joint label set. -/
theorem hullMoment_degree_charge (I : K[X] →ₗ[K] K) (F : K[X]) (free : Finset σ) (i : σ) :
    (hullMoment I F free).degreeOf i ≤ if i ∈ free then 1 else 0 := by
  let f := fun t : Finset σ => MvPolynomial.monomial (squarefreeExponent t)
    ((-1 : K)^t.card * I (F * X^(free.card-t.card)))
  have bound (t : Finset σ) (part : t ⊆ free) :
      (f t).degreeOf i ≤ if i ∈ free then 1 else 0 := by
    by_cases z : (-1 : K)^t.card * I (F * X^(free.card-t.card)) = 0
    · simp [f,z]
    · change (MvPolynomial.monomial (squarefreeExponent t)
          ((-1 : K)^t.card * I (F * X^(free.card-t.card)))).degreeOf i ≤ _
      rw [MvPolynomial.degreeOf_monomial_eq _ _ z]
      by_cases there : i ∈ t
      · simp [squarefreeExponent,there,part there]
      · simp [squarefreeExponent,there]
  have sumBound (T : Finset (Finset σ)) (parts : T ⊆ free.powerset) :
      (∑ t ∈ T, f t).degreeOf i ≤ if i ∈ free then 1 else 0 := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert t T no old =>
      rw [Finset.sum_insert no]
      exact (MvPolynomial.degreeOf_add_le i _ _).trans
        (max_le (bound t (Finset.mem_powerset.mp (parts (Finset.mem_insert_self _ _))))
          (old (fun _ hi => parts (Finset.mem_insert_of_mem hi))))
  exact sumBound _ (fun _ h => h)

/-- Every free clock has exponent at most one in the moment polynomial. -/
theorem hullMoment_degree_le_one (I : K[X] →ₗ[K] K) (F : K[X]) (free : Finset σ) (i : σ) :
    (hullMoment I F free).degreeOf i ≤ 1 := by
  refine (hullMoment_degree_charge I F free i).trans ?_
  split <;> decide

/-- A single nonzero moment in the reachable coefficient range
makes the actual gate nonzero in any coefficient field. -/
theorem hullMoment_ne_zero_of_shift (I : K[X] →ₗ[K] K) (F : K[X]) (free : Finset σ)
    (j : ℕ) (fits : j ≤ free.card) (paid : I (F*X^j) ≠ 0) :
    hullMoment I F free ≠ 0 := by
  obtain ⟨t, ht, size⟩ := Finset.exists_subset_card_eq
    (s:=free) (n:=free.card-j) (by omega)
  intro z
  have v := hullMoment_coeff I F free t ht
  rw [z, AddMonoidAlgebra.coeff_zero, show free.card-t.card=j by omega] at v
  exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) paid) v.symm

section Ordered

open RKCert.ReviewedNative.UnitBetaSquareMass

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- The formal square mass implies some reachable shifted moment of
any nonzero fixed hull is nonzero, even when its sign changes. -/
theorem exists_mass_shift_ne_zero {F : K[X]} (notzero : F ≠ 0) :
    ∃ j ≤ F.natDegree, mass (F*X^j) ≠ 0 := by
  by_contra! no
  have e := congrArg (fun Q : K[X] => mass (F*Q))
    (F.as_sum_range_C_mul_X_pow' (Nat.lt_succ_self F.natDegree))
  have gone : mass (F*F) = 0 := by
    rw [e, Finset.mul_sum, map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    have shape : F*(C (F.coeff j)*X^j) = C (F.coeff j)*(F*X^j) := by ring
    rw [shape,mass_C_mul,no j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),mul_zero]
  have pos : 0 < mass (F^2) := by
    simpa only [betaWeight,pow_zero,mul_one,one_mul] using mass_beta_square_pos 0 0 notzero
  exact (ne_of_gt pos) (by simpa only [pow_two] using gone)

/-- Actual cardinal-weight moment gates are nonzero for a nonzero
fixed hull and enough independent free labels. -/
theorem mass_hullMoment_ne_zero {F : K[X]} (notzero : F ≠ 0) (free : Finset σ)
    (size : F.natDegree ≤ free.card) : hullMoment mass F free ≠ 0 := by
  obtain ⟨j,hj,pay⟩ := exists_mass_shift_ne_zero notzero
  exact hullMoment_ne_zero_of_shift mass F free j (hj.trans size) pay

end Ordered

end RKResearch.Certified.ParametricNodalMoments
