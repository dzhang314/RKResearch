module

public import RKCert.ReviewedNative.PaidReflectedVandermonde
public import RKCert.ReviewedNative.ACWordSeparation
public import RKCert.ReviewedNative.ReflectedMoments
public import RKCert.ReviewedNative.RowAnnihilator

import RKCert.ReviewedNative.DIRKOrderSix
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Paid weighted separation on the actual A,C word model -/

namespace RKResearch.Certified.Graded

open RKResearch FiniteRootedTree Module Reverse RingNodeInterpolation
open scoped BigOperators Matrix FiniteRootedTree

abbrev wordBetaDen (R : Type*) [CommSemiring R] (m n : ℕ) : R :=
  ((n.ascFactorial (m+1) : ℕ) : R)

abbrev wordBetaRise (R : Type*) [CommSemiring R] (m k : ℕ) : R :=
  (((m+1).ascFactorial k : ℕ) : R)

/-- The literal weighted tests on A,C word trees, with the denominator
cleared before choosing a coefficient field. -/
def HasWeightedACWordOrder {ι R : Type*} [Fintype ι] [CommSemiring R]
    (m r : ℕ) (A : Matrix ι ι R) (b : ι → R) : Prop :=
  ∀ t : FiniteRootedTree, ACWordTree t → (t.order : ℕ) ≤ r →
    wordBetaDen R m t.order * row b (normTree A t) = 1

section Cleared

variable {ι R : Type*} [Fintype ι] [CommSemiring R]
    {A : Matrix ι ι R} {b : ι → R} {m r : ℕ}

/-- The paid clock probe follows by attaching actual leaves. -/
theorem HasWeightedACWordOrder.clock_probe
    (ho : HasWeightedACWordOrder m r A b) {t : FiniteRootedTree}
    (ht : ACWordTree t) (a : ℕ) (pay : (t.order : ℕ)+a ≤ r) :
    wordBetaDen R m ((t.order : ℕ)+a) * probe A b a (normTree A t) = 1 := by
  induction a generalizing t with
  | zero =>
    simpa only [Nat.add_zero, probe, pow_zero, mul_one] using ho t ht (by omega)
  | succ a ih =>
    let u := (t ◂ .leaf)
    have eo : (u.order : ℕ) = (t.order : ℕ)+1 := by
      simp only [u, order, PNat.add_coe, PNat.one_coe]
    have same : probe A b (a+1) (normTree A t) = probe A b a (normTree A u) := by
      rw [show u = (t ◂ .leaf) from rfl, normTree_clock]
      simp only [probe, row_apply, dotProduct, diag_apply, pow_succ]
      apply Finset.sum_congr rfl
      intro i _
      ac_rfl
    rw [same, ← show (u.order : ℕ)+a = (t.order : ℕ)+(a+1) by omega]
    exact ih (ACWordTree.clock ht) (by omega)

private theorem wordBetaDen_head (m n : ℕ) :
    wordBetaDen R (m+1) n = (n : R) * wordBetaDen R m (n+1) := by
  simpa only [wordBetaDen, Nat.ascFactorial_succ, Nat.cast_mul, Nat.succ_eq_add_one] using
    congrArg (fun z : ℕ => (z : R)) (Nat.succ_ascFactorial n (m+1)).symm

/-- One actual transpose tap spends one paid word size and raises the
weight shift by one. This is the cleared unary wrap, even over a semiring. -/
theorem HasWeightedACWordOrder.transpose_step
    (ho : HasWeightedACWordOrder m (r+1) A b) :
    HasWeightedACWordOrder (m+1) r A (mat A.transpose b) := by
  intro t ht pay
  have eo : ((.leaf ◂ t).order : ℕ) = (t.order : ℕ)+1 := by
    simp only [order, PNat.add_coe, PNat.one_coe, Nat.add_comm]
  have raw := ho (.leaf ◂ t) (ACWordTree.primitive ht) (by rw [eo]; omega)
  rw [eo, normTree_unary, map_smul, smul_eq_mul] at raw
  have dual : row (mat A.transpose b) (normTree A t) =
      row b (mat A (normTree A t)) := by
    rw [row_apply, row_apply, mat_apply, mat_apply, Matrix.dotProduct_mulVec,
      Matrix.mulVec_transpose]
  rw [wordBetaDen_head, dual]
  rw [mul_assoc, mul_left_comm]
  exact raw

/-- Every actual transpose power preserves the combined shift/size budget. -/
theorem HasWeightedACWordOrder.transpose_pow {k : ℕ}
    (ho : HasWeightedACWordOrder m (r+k) A b) :
    HasWeightedACWordOrder (m+k) r A ((mat A.transpose ^ k) b) := by
  induction k generalizing r with
  | zero =>
    rw [pow_zero]
    exact ho
  | succ k ih =>
    have smaller : HasWeightedACWordOrder m ((r+1)+k) A b := by
      rwa [show (r+1)+k = r+(k+1) by omega]
    rw [pow_succ']
    change HasWeightedACWordOrder (m+(k+1)) r A (mat A.transpose ((mat A.transpose ^ k) b))
    simpa only [Nat.add_assoc] using (ih smaller).transpose_step

end Cleared

section Reflected

variable {ι R : Type*} [Fintype ι] [CommRing R]
    {A : Matrix ι ι R} {b : ι → R} {m r : ℕ}

private theorem wordBetaDen_tail (m n : ℕ) :
    wordBetaDen R (m+1) n = ((n+m+1 : ℕ) : R) * wordBetaDen R m n := by
  simp only [wordBetaDen, Nat.ascFactorial_succ, Nat.cast_mul, Nat.add_assoc]

/-- The reflected shift works on admitted word columns with no divisions. -/
theorem HasWeightedACWordOrder.reflected_probe
    (ho : HasWeightedACWordOrder m r A b) {t : FiniteRootedTree}
    (ht : ACWordTree t) (a k : ℕ) (pay : (t.order : ℕ)+a+k ≤ r) :
    wordBetaDen R (m+k) ((t.order : ℕ)+a) * reflectedProbe A b a k (normTree A t) =
      wordBetaRise R m k := by
  induction k generalizing a with
  | zero =>
    simpa only [Nat.add_zero, reflectedProbe_zero_right, wordBetaRise,
      Nat.ascFactorial_zero, Nat.cast_one] using ho.clock_probe ht a (by omega)
  | succ k ih =>
    let n := (t.order : ℕ)+a
    have p0 : wordBetaDen R (m+k) n * reflectedProbe A b a k (normTree A t) =
        wordBetaRise R m k := ih a (by omega)
    have p1 : wordBetaDen R (m+k) (n+1) * reflectedProbe A b (a+1) k (normTree A t) =
        wordBetaRise R m k := by
      simpa only [n, Nat.add_assoc] using ih (a+1) (by omega)
    rw [reflectedProbe_succ_right, mul_sub]
    change wordBetaDen R (m+k+1) n * reflectedProbe A b a k (normTree A t) -
      wordBetaDen R (m+k+1) n * reflectedProbe A b (a+1) k (normTree A t) =
        wordBetaRise R m (k+1)
    have h0 : wordBetaDen R (m+k+1) n * reflectedProbe A b a k (normTree A t) =
        ((n+(m+k)+1 : ℕ) : R) * wordBetaRise R m k := by
      rw [wordBetaDen_tail, mul_assoc, p0]
    have h1 : wordBetaDen R (m+k+1) n * reflectedProbe A b (a+1) k (normTree A t) =
        (n : R) * wordBetaRise R m k := by
      rw [wordBetaDen_head, mul_assoc, p1]
    rw [h0, h1]
    simp only [wordBetaRise, Nat.ascFactorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

end Reflected

section Rank

variable {ι K : Type*} [Fintype ι] [Field K]
    {A : Matrix ι ι K} {b : ι → K} {m r : ℕ}

private theorem wordBetaClockTree (j : ℕ) : ACWordTree (clockTree j) := by
  have bushes (k : ℕ) : ACWordTree ((.leaf : FiniteRootedTree).addBush k) := by
    induction k with
    | zero => simpa only [addBush] using ACWordTree.leaf
    | succ k ih => simpa only [addBush] using ACWordTree.clock ih
  simpa only [clockTree, bushyTree, Nat.natPred_succPNat] using bushes j

private theorem wordBetaProbe_value (ho : HasWeightedACWordOrder m r A b)
    (paid : IsUnit ((m+r).factorial : K)) {t : FiniteRootedTree} (ht : ACWordTree t)
    (k : ℕ) (pay : (t.order : ℕ)+k ≤ r) :
    reflectedProbe A b 0 k (normTree A t) =
      wordBetaRise K m k * (wordBetaDen K (m+k) t.order)⁻¹ := by
  have hpos := t.order.pos
  have live : wordBetaDen K (m+k) t.order ≠ 0 :=
    (ascFactorial_isUnit_of_factorial (s := (t.order : ℕ)) (k := m+k+1)
      paid hpos (by omega)).ne_zero
  apply mul_left_cancel₀ live
  have read := ho.reflected_probe ht 0 k (by omega)
  simp only [Nat.add_zero] at read
  rw [read, mul_left_comm, mul_inv_cancel₀ live, mul_one]

private theorem wordBetaProbe_zeroSpace (ho : HasWeightedACWordOrder m r A b)
    (paid : IsUnit ((m+r).factorial : K)) (q k : ℕ) (pay : q+1+k ≤ r) :
    acWordZeroSpace A q ≤ (reflectedProbe A b 0 k).ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t,u,ht,hu,he,hdeg,rfl⟩
  change reflectedProbe A b 0 k (normTree A t - normTree A u) = 0
  have p0 := wordBetaProbe_value ho paid ht k (by omega)
  have p1 := wordBetaProbe_value ho paid hu k (by rw [← he]; omega)
  rw [map_sub, p0, p1, he, sub_self]

private theorem wordBetaProbe_coeffEval (ho : HasWeightedACWordOrder m r A b)
    (paid : IsUnit ((m+r).factorial : K)) {q : ℕ} (a : Fin (q+1) → K)
    (k : ℕ) (pay : q+1+k ≤ r) :
    reflectedProbe A b 0 k (coeffEval A q a) =
      wordBetaRise K m k * ∑ j : Fin (q+1), a j * (wordBetaDen K (m+k) (j.val+1))⁻¹ := by
  rw [coeffEval_apply, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, smul_eq_mul,
    wordBetaProbe_value ho paid (wordBetaClockTree j.val) k
      (by rw [order_clockTree]; have := j.isLt; omega), order_clockTree]
  ring

private theorem wordBeta_coeff_kernel (ho : HasWeightedACWordOrder m r A b)
    (paid : IsUnit ((m+r).factorial : K)) {n e : ℕ} (pay : e+2*(n+1) ≤ r)
    (a : Fin (n+2) → K) (origin : a 0 = 0)
    (tests : ∀ i : Fin (n+1), reflectedProbe A b 0 (e+i.val) (coeffEval A (n+1) a) = 0) :
    a = 0 := by
  have hp : IsUnit ((2+(m+e)+2*n).factorial : K) :=
    RingNodeInterpolation.factorialUnit_mono (by omega : 2+(m+e)+2*n ≤ m+r) paid
  have z : (fun j : Fin (n+1) => a j.succ) = 0 := by
    refine RingNodeInterpolation.reflected_invAscFactorial_kernel
      (a := 2) (m := m+e) (n := n) (by decide) hp _ ?_
    intro i
    have hi := i.isLt
    have ri : wordBetaRise K m (e+i.val) ≠ 0 :=
      (ascFactorial_isUnit_of_factorial (s := m+1) (k := e+i.val)
        paid (by omega) (by omega)).ne_zero
    have h := tests i
    rw [wordBetaProbe_coeffEval ho paid a _ (by omega), Fin.sum_univ_succ,
      origin, zero_mul, zero_add] at h
    simpa only [wordBetaDen, Fin.val_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      using (mul_eq_zero.mp h).resolve_left ri
  ext i
  exact Fin.cases origin (fun j => congrFun z j) i

end Rank

section Midpoint

variable {ι K : Type*} [Fintype ι] [Field K] {m r : ℕ}
    {A : Matrix ι ι K} {b : ι → K} {o t : ι}

/-- The degree-(n+1) clock range adds n+2 dimensions to the corresponding
word defects through size 2(n+1), using a zero physical row. -/
theorem HasWeightedACWordOrder.midpoint_rank_succ
    (ho : HasWeightedACWordOrder m r A b) (n : ℕ)
    (paid : IsUnit ((m+r).factorial : K)) (pay : 2*(n+1) ≤ r) (hr : ∀ j, A o j = 0) :
    finrank K ↥((coeffEval A (n+1)).range ⊔ acWordZeroSpace A (n+1)) =
      n+2 + finrank K (acWordZeroSpace A (n+1)) := by
  apply finrank_range_sup_eq_of_separation
  intro a ha
  have h0 : coeffEval A (n+1) a o = 0 :=
    LinearMap.mem_ker.mp (acWordZeroSpace_at_zero_row hr (n+1) ha)
  apply wordBeta_coeff_kernel ho paid (n := n) (e := 0) (by omega) a
    ((coeffEval_at_zero_row hr (n+1) a).symm.trans h0)
  intro i
  have hi := i.isLt
  exact LinearMap.mem_ker.mp (wordBetaProbe_zeroSpace ho paid (n+1) (0+i.val) (by omega) ha)

/-- One extra paid size shifts the same kernel by one and excludes the
actual live clock-one coordinate from the weighted midpoint. -/
theorem HasWeightedACWordOrder.endpoint_out_succ
    (ho : HasWeightedACWordOrder m r A b) (n : ℕ)
    (paid : IsUnit ((m+r).factorial : K)) (pay : 2*(n+1)+1 ≤ r) (hr : ∀ j, A o j = 0)
    (live : b t ≠ 0) (clock : nodes A t = 1) :
    coordinate (K := K) t ∉ (coeffEval A (n+1)).range ⊔ acWordZeroSpace A (n+1) := by
  classical
  intro ht
  have zero : nodes A o = 0 := by simp [nodes, Matrix.mulVec, dotProduct, hr]
  have nt : o ≠ t := by
    rintro rfl
    exact zero_ne_one (zero.symm.trans clock)
  have e0 : coordinate (K := K) t o = 0 := by simp [coordinate, nt]
  obtain ⟨_,⟨a,rfl⟩,d,hd,eq⟩ := Submodule.mem_sup.mp ht
  have d0 : d o = 0 := LinearMap.mem_ker.mp (acWordZeroSpace_at_zero_row hr (n+1) hd)
  have at0 := congrFun eq o
  have origin : a 0 = 0 := by
    simpa only [Pi.add_apply, coeffEval_at_zero_row hr, d0, add_zero, e0] using at0
  have tests (i : Fin (n+1)) :
      reflectedProbe A b 0 (1+i.val) (coeffEval A (n+1) a) = 0 := by
    have hi := i.isLt
    have dy : reflectedProbe A b 0 (1+i.val) d = 0 :=
      LinearMap.mem_ker.mp (wordBetaProbe_zeroSpace ho paid (n+1) (1+i.val) (by omega) hd)
    have yt : reflectedClock A t = 0 := by simp [reflectedClock, clock]
    have ty : reflectedProbe A b 0 (1+i.val) (coordinate (K := K) t) = 0 := by
      simp only [reflectedProbe, row_coordinate, pow_zero, mul_one, yt,
        zero_pow (by omega : 1+i.val ≠ 0), mul_zero]
    have e := congrArg (reflectedProbe A b 0 (1+i.val)) eq
    rwa [map_add, dy, add_zero, ty] at e
  have az := wordBeta_coeff_kernel ho paid (n := n) (e := 1) (by omega) a origin tests
  rw [az, map_zero, zero_add] at eq
  have dz : reflectedProbe A b 0 0 d = 0 :=
    LinearMap.mem_ker.mp (wordBetaProbe_zeroSpace ho paid (n+1) 0 (by omega) hd)
  exact live (by simpa only [eq, reflectedProbe, row_coordinate, pow_zero, mul_one] using dz)

/-- Five genuine clock dimensions in addition to the fourth word defects.
Through size eight, a zero physical row replaces one reflected probe. -/
theorem HasWeightedACWordOrder.midpoint_rank
    (ho : HasWeightedACWordOrder m r A b)
    (paid : IsUnit ((m+r).factorial : K)) (pay : 8 ≤ r) (hr : ∀ j, A o j = 0) :
    finrank K ↥((coeffEval A 4).range ⊔ acWordZeroSpace A 4) =
      5 + finrank K (acWordZeroSpace A 4) :=
  ho.midpoint_rank_succ 3 paid pay hr

/-- At size nine the same reflected kernel, at shift m+1, excludes the
actual live clock-one coordinate from the weighted word midpoint. -/
theorem HasWeightedACWordOrder.endpoint_out
    (ho : HasWeightedACWordOrder m r A b)
    (paid : IsUnit ((m+r).factorial : K)) (pay : 9 ≤ r) (hr : ∀ j, A o j = 0)
    (live : b t ≠ 0) (clock : nodes A t = 1) :
    coordinate (K := K) t ∉ (coeffEval A 4).range ⊔ acWordZeroSpace A 4 :=
  ho.endpoint_out_succ 3 paid pay hr live clock

end Midpoint
end RKResearch.Certified.Graded
