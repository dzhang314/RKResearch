module

public import RKCert.ReviewedNative.ERK10FixedQ29AdicPaidBarycentric

@[expose] public section

/-! The cleared numerator of a signed mass vector. Each vanished moment removes
one possible top coefficient, without inverting any node differences. -/
namespace RKResearch.Certified.SignedCofactorMoments

open Polynomial PaidBarycentric
open scoped BigOperators

noncomputable section

variable {R ι : Type*} [CommRing R] [DecidableEq ι]

/-- The power moment of masses on a finite set of labels. -/
def powerMoment (s : Finset ι) (x w : ι → R) (r : ℕ) : R :=
  ∑ i ∈ s, w i * x i ^ r

/-- The signed sum of the products with one nodal factor omitted. -/
def cofactorNumerator (s : Finset ι) (x w : ι → R) : Polynomial R :=
  ∑ i ∈ s, C (w i) * rootPoly (s.erase i) x

/-- At a label's node all the other summands vanish, even with repeated nodes. -/
theorem cofactorNumerator_eval {s : Finset ι} (x w : ι → R) {i : ι} (hi : i ∈ s) :
    (cofactorNumerator s x w).eval (x i) = w i * Den s x i := by
  change (evalRingHom (x i)) (∑ j ∈ s, C (w j) * rootPoly (s.erase j) x) = _
  rw [map_sum, Finset.sum_eq_single i]
  · change (C (w i) * rootPoly (s.erase i) x).eval (x i) = _
    rw [eval_mul, eval_C, eval_rootPoly, Den]
  · intro j _ ne
    have him : i ∈ s.erase j := Finset.mem_erase.mpr ⟨Ne.symm ne, hi⟩
    change (C (w j) * rootPoly (s.erase j) x).eval (x i) = _
    rw [eval_mul, rootPoly_eval_zero x him, mul_zero]
  · exact fun hn => (hn hi).elim

private theorem cofactor_mul_X (s : Finset ι) (x w : ι → R) :
    cofactorNumerator s x w * X =
      C (powerMoment s x w 0) * rootPoly s x +
        cofactorNumerator s x (fun i => w i * x i) := by
  unfold cofactorNumerator powerMoment
  simp only [pow_zero, mul_one, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [rootPoly_erase x hi, map_mul]
  calc
    C (w i) * rootPoly (s.erase i) x * X =
        C (w i) * (X * rootPoly (s.erase i) x) := by
          rw [mul_assoc, mul_comm (rootPoly (s.erase i) x) (X : Polynomial R)]
    _ = C (w i) * (((X - C (x i)) + C (x i)) * rootPoly (s.erase i) x) := by
          rw [sub_add_cancel]
    _ = C (w i) * ((X - C (x i)) * rootPoly (s.erase i) x) +
        C (w i) * C (x i) * rootPoly (s.erase i) x := by
          simp only [add_mul, mul_add, mul_assoc]

private theorem cofactor_mul_pow_of_zero (s : Finset ι) (x w : ι → R) (r : ℕ)
    (hz : ∀ k < r, powerMoment s x w k = 0) :
    cofactorNumerator s x w * X ^ r = cofactorNumerator s x (fun i => w i * x i ^ r) := by
  induction r with
  | zero => simp only [pow_zero, mul_one]
  | succ r ih =>
    have he := ih (fun k hk => hz k (Nat.lt_succ_of_lt hk))
    have hz' : powerMoment s x (fun i => w i * x i ^ r) 0 = 0 := by
      simpa only [powerMoment, pow_zero, mul_one] using hz r (Nat.lt_succ_self r)
    calc
      cofactorNumerator s x w * X ^ (r + 1) =
          (cofactorNumerator s x w * X ^ r) * X := by rw [pow_succ, mul_assoc]
      _ = cofactorNumerator s x (fun i => w i * x i ^ r) * X := by rw [he]
      _ = C (powerMoment s x (fun i => w i * x i ^ r) 0) * rootPoly s x +
          cofactorNumerator s x (fun i => w i * x i ^ r * x i) :=
            cofactor_mul_X s x _
      _ = cofactorNumerator s x (fun i => w i * x i ^ (r + 1)) := by
            simp only [hz', map_zero, zero_mul, zero_add, pow_succ, mul_assoc]

private theorem cofactor_top_coeff [Nontrivial R] (s : Finset ι) (x w : ι → R) :
    (cofactorNumerator s x w).coeff (s.card - 1) = powerMoment s x w 0 := by
  rw [cofactorNumerator, finsetSum_coeff, powerMoment]
  apply Finset.sum_congr rfl
  intro i hi
  have hroot := rootPoly_natDegree (s.erase i) x
  rw [Finset.card_erase_of_mem hi] at hroot
  rw [coeff_C_mul, ← hroot, coeff_natDegree, (rootPoly_monic _ _).leadingCoeff, pow_zero]

private theorem cofactor_high_coeff_zero [Nontrivial R] (s : Finset ι) (x w : ι → R)
    {k : ℕ} (hk : s.card ≤ k) : (cofactorNumerator s x w).coeff k = 0 := by
  rw [cofactorNumerator, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  have hcard : 0 < s.card := Finset.card_pos.mpr ⟨i, hi⟩
  have hd : (rootPoly (s.erase i) x).natDegree < k := by
    rw [rootPoly_natDegree, Finset.card_erase_of_mem hi]
    omega
  rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt hd, mul_zero]

private theorem moment_read [Nontrivial R] (s : Finset ι) (x w : ι → R) (r : ℕ)
    (hz : ∀ k < r, powerMoment s x w k = 0) :
    powerMoment s x w r =
      if r ≤ s.card - 1 then (cofactorNumerator s x w).coeff (s.card - 1 - r) else 0 := by
  have h := congrArg (fun f : Polynomial R => f.coeff (s.card - 1))
    (cofactor_mul_pow_of_zero s x w r hz)
  change (cofactorNumerator s x w * X ^ r).coeff (s.card - 1) =
    (cofactorNumerator s x (fun i => w i * x i ^ r)).coeff (s.card - 1) at h
  rw [coeff_mul_X_pow', cofactor_top_coeff s x (fun i => w i * x i ^ r)] at h
  simpa only [powerMoment, pow_zero, mul_one] using h.symm

/-- After the lower moments vanish, the next moment is the next top coefficient. -/
theorem cofactorNumerator_coeff_of_paid [Nontrivial R] (s : Finset ι) (x w : ι → R)
    {r : ℕ} (hr : r < s.card) (hz : ∀ k < r, powerMoment s x w k = 0) :
    (cofactorNumerator s x w).coeff (s.card - 1 - r) = powerMoment s x w r := by
  have h : r ≤ s.card - 1 := by omega
  simpa only [ite_eq_left h] using (moment_read s x w r hz).symm

/-- The first `r` moments vanish exactly when the cleared numerator loses
`r` top coefficients. At and beyond `s.card` the bound means zero polynomial,
including the empty set. -/
theorem cofactorNumerator_degree_lt_iff [Nontrivial R] (s : Finset ι)
    (x w : ι → R) (r : ℕ) :
    (cofactorNumerator s x w).degree < ((s.card - r : ℕ) : WithBot ℕ) ↔
      ∀ k < r, powerMoment s x w k = 0 := by
  rw [degree_lt_iff_coeff_zero (cofactorNumerator s x w) (s.card - r)]
  induction r with
  | zero =>
    constructor
    · intro _ k hk
      exact (Nat.not_lt_zero k hk).elim
    · intro _ k hk
      exact cofactor_high_coeff_zero s x w (by simpa only [Nat.sub_zero] using hk)
  | succ r ih =>
    constructor
    · intro hc k hk
      have hz : ∀ j < r, powerMoment s x w j = 0 :=
        ih.mp (fun j hj => hc j (by omega))
      by_cases hkr : k < r
      · exact hz k hkr
      have he : k = r := by omega
      subst k
      by_cases hr : r ≤ s.card - 1
      · rw [moment_read s x w r hz, ite_eq_left hr]
        exact hc _ (by omega)
      · rw [moment_read s x w r hz, ite_eq_right hr]
    · intro hz k hk
      have hlower : ∀ j < r, powerMoment s x w j = 0 :=
        fun j hj => hz j (Nat.lt_succ_of_lt hj)
      by_cases hold : s.card - r ≤ k
      · exact ih.mpr hlower k hold
      have hr : r < s.card := by omega
      have he : k = s.card - 1 - r := by omega
      rw [he, cofactorNumerator_coeff_of_paid s x w hr hlower]
      exact hz r (Nat.lt_succ_self r)

end
end RKResearch.Certified.SignedCofactorMoments
