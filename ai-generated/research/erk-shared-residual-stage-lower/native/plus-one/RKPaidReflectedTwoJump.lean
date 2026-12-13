module

public import RKCert.ReviewedNative.Chronological.JetReduction
public import RKCert.ReviewedNative.EndpointAdjoint
public import RKCert.ReviewedNative.ReflectedPolynomialBudget

import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Two paid reverse defects at grade six

The existing primitive adjoint flag supplies all the paired annihilation
identities. Its levels four and five are the two defect spaces, with
maximum reverse grades five and six. The only weight used as a divisor
is the last active weight. Earlier output weights may vanish.
-/
namespace RKResearch.Certified.Graded.Reverse.BackwardPaid

open RKResearch Module
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K] {s p : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}

/-- Successive divided-power scalars, incorporating normalization by
the last active weight. -/
private def weightScale (β : K) : ℕ → K
  | 0 => β⁻¹
  | k+1 => weightScale β k / ((k+1 : ℕ) : K)

private theorem weightScale_ne (ho : HasOrder p A b) (live : b (Fin.last s) ≠ 0)
    (k : ℕ) (paid : k ≤ p) : weightScale (b (Fin.last s)) k ≠ 0 := by
  induction k with
  | zero => simpa only [weightScale] using inv_ne_zero live
  | succ k ih =>
    exact div_ne_zero (ih (by omega)) (ho.natCast_isUnit (by omega) paid).ne_zero

private theorem weightScale_mul_succ (β : K) (k : ℕ) (paid : ((k+1 : ℕ) : K) ≠ 0) :
    ((k+1 : ℕ) : K) * weightScale β (k+1) = weightScale β k := by
  rw [weightScale, mul_comm, div_mul_cancel₀ _ paid]

private abbrev weightedRead (A : Matrix (Fin (s+1)) (Fin (s+1)) K)
    (b : Fin (s+1) → K) (k : ℕ) : Fin (s+1) → K :=
  weightScale (b (Fin.last s)) k • reflectedStageWeight A b k

private theorem weightedRead_clock (ho : HasOrder p A b) (k : ℕ) (paid : k+1 ≤ p) :
    ((k+1 : ℕ) : K) • weightedRead A b (k+1) =
      diag (reflectedClock A) (weightedRead A b k) := by
  ext i
  simp only [weightedRead, Pi.smul_apply, smul_eq_mul, diag_apply, reflectedStageWeight]
  rw [←mul_assoc, weightScale_mul_succ _ _ (ho.natCast_isUnit (by omega) paid).ne_zero, pow_succ]
  ring

private theorem weightedRead_primitive (ho : HasOrder p A b) (k : ℕ) (paid : k+1 ≤ p) :
    weightedRead A b (k+1) - mat A.transpose (weightedRead A b k) =
      -(weightScale (b (Fin.last s)) (k+1)) • reflectedStageRow A b k := by
  have h := weightScale_mul_succ (b (Fin.last s)) k
    (ho.natCast_isUnit (by omega) paid).ne_zero
  ext i
  simp only [weightedRead, reflectedStageRow, ←mat_apply, map_smul,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  linear_combination (mat A.transpose (reflectedStageWeight A b k) i)*h

private theorem literal_lastActive (live : b (Fin.last s) ≠ 0) :
    LastActive b (Fin.last s) :=
  ⟨live, fun i h => (not_lt_of_ge (Fin.le_last i) h).elim⟩

private theorem weightedRead_at_last (strict : ∀ i j, i ≤ j → A i j = 0)
    (live : b (Fin.last s) ≠ 0) (first : firstSeed A b = 0) (k : ℕ) :
    weightedRead A b k (Fin.last s) = if k = 0 then 1 else 0 := by
  have z := (literal_lastActive live).reflected_zero strict first
  cases k with
  | zero => simp [weightedRead, weightScale, reflectedStageWeight, live]
  | succ k => simp [weightedRead, reflectedStageWeight, z]

private abbrev clockPow (A : Matrix (Fin (s+1)) (Fin (s+1)) K) (k : ℕ) : Fin (s+1) → K :=
  fun i => reflectedClock A i^k

private theorem clockPow_tree (A : Matrix (Fin (s+1)) (Fin (s+1)) K) (k : ℕ) :
    clockPow A k ∈ treeSpace A k := by
  induction k with
  | zero =>
    have eq : clockPow A 0 = (1 : Fin (s+1) → K) := by
      ext i
      simp [clockPow]
    rw [eq]
    exact one_mem_treeSpace A 0
  | succ k ih =>
    have e := reflectedClock_treeSpace A k ih
    change diag (reflectedClock A) (clockPow A k) ∈ treeSpace A (k+1) at e
    have eq : diag (reflectedClock A) (clockPow A k) = clockPow A (k+1) := by
      ext i
      simp [clockPow, pow_succ, mul_comm]
    rwa [eq] at e

private theorem weightedRead_pair_clock (ho : HasOrder p A b) (k i : ℕ)
    (paid : i+k+1 ≤ p) :
    row (weightedRead A b k) (clockPow A i) =
      weightScale (b (Fin.last s)) k / ((i+k+1 : ℕ) : K) := by
  have eq : row (reflectedStageWeight A b k) (clockPow A i) =
      reflectedProbe A b 0 (i+k) 1 := by
    simp only [row_apply, dotProduct, reflectedStageWeight, clockPow,
      reflectedProbe, pow_zero, mul_one, Pi.one_apply, pow_add]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have z := reflected_power_mass ho (i+k) paid
  have h : reflectedProbe A b 0 (i+k) 1 = 1 / ((i+k+1 : ℕ) : K) :=
    (eq_div_iff (ho.natCast_isUnit (by omega) paid).ne_zero).mpr (by simpa only [mul_comm] using z)
  rw [row_apply, smul_dotProduct, smul_eq_mul, ←row_apply, eq, h, mul_one_div]

/-- Short reflected clock columns are independent modulo the paid
degree-five reverse flag. Their six nonconstant coefficients are
separated by the native shifted Hilbert system. -/
private theorem reflectedBand_sep (strict : ∀ i j, i ≤ j → A i j = 0)
    (ho : HasOrder p A b) (hp : 12 ≤ p) (live : b (Fin.last s) ≠ 0)
    (first : firstSeed A b = 0) (a : Fin 7 → K)
    (mem : Fintype.linearCombination K (fun k : Fin 7 => weightedRead A b k.val) a ∈
      primitiveBack A b 4) : a = 0 := by
  let w := Fintype.linearCombination K (fun k : Fin 7 => weightedRead A b k.val) a
  have tail := (literal_lastActive live).primitiveBack_tail strict first 4 mem
  have z : w (Fin.last s) = 0 := mem_tailZero.mp tail _ le_rfl
  have leading : w (Fin.last s) = a 0 := by
    change (∑ k : Fin 7, a k • weightedRead A b k.val) (Fin.last s) = a 0
    rw [Finset.sum_apply, Fin.sum_univ_succ]
    simp [weightedRead_at_last strict live first, Fin.val_succ]
  have a0 : a 0 = 0 := leading.symm.trans z
  have tests (i : Fin 6) :
      (∑ k : Fin 6, (a k.succ * weightScale (b (Fin.last s)) k.succ.val) /
        ((i.val+k.val+2 : ℕ) : K)) = 0 := by
    have h : row w (clockPow A i.val) = 0 := mem_annih.mp
      (primitiveBack_annih ho i.val 4 (by have := i.isLt; omega) mem) _
      (clockPow_tree A i.val)
    have eval : row w (clockPow A i.val) =
        ∑ k : Fin 7, (a k * weightScale (b (Fin.last s)) k.val) /
          ((i.val+k.val+1 : ℕ) : K) := by
      change row (∑ k : Fin 7, a k • weightedRead A b k.val) (clockPow A i.val) = _
      rw [row_apply, sum_dotProduct]
      apply Finset.sum_congr rfl
      intro k _
      rw [smul_dotProduct, smul_eq_mul, ←row_apply,
        weightedRead_pair_clock ho _ _ (by have := i.isLt; have := k.isLt; omega)]
      simp [div_eq_mul_inv, mul_assoc]
    rw [eval, Fin.sum_univ_succ, a0, zero_mul, zero_div, zero_add] at h
    simpa only [Fin.val_succ, Nat.add_assoc] using h
  have all := moments_detect ho (n:=6) (d:=2) (by decide) (by omega)
    (fun i j => by have := i.isLt; have := j.isLt; omega)
    (fun k : Fin 6 => a k.succ * weightScale (b (Fin.last s)) k.succ.val) tests
  ext k
  refine Fin.cases a0 (fun l => ?_) k
  exact (mul_eq_zero.mp (all l)).resolve_right
    (weightScale_ne ho live _ (by have := l.succ.isLt; omega))

private abbrev revRows (K : Type*) [Field K] (s : ℕ) :
    (Fin s → K) ≃ₗ[K] (Fin s → K) :=
  LinearEquiv.funCongrLeft K K Fin.revPerm

private abbrev revOp (A : Matrix (Fin s) (Fin s) K) :
    (Fin s → K) →ₗ[K] (Fin s → K) :=
  (revRows K s).toLinearMap.comp ((mat A.transpose).comp (revRows K s).toLinearMap)

private theorem revOp_rev (A : Matrix (Fin s) (Fin s) K) (v : Fin s → K) :
    revOp A (revRows K s v) = revRows K s (mat A.transpose v) := by
  have eq : revRows K s (revRows K s v) = v := by
    ext i
    change v i.rev.rev = v i
    rw [Fin.rev_rev]
  change revRows K s (mat A.transpose (revRows K s (revRows K s v))) = _
  rw [eq]

private theorem revOp_strict {A : Matrix (Fin s) (Fin s) K}
    (strict : ∀ i j, i ≤ j → A i j = 0) :
    Chronological.StrictCausal (revOp A) := by
  intro i v h
  change mat A.transpose (revRows K s v) i.rev = 0
  apply causal_transpose strict i.rev
  intro j hj
  change j.rev.val < i.rev.rev.val at hj
  rw [Fin.rev_rev] at hj
  exact h j.rev hj

private theorem revRows_diag (x v : Fin s → K) :
    revRows K s (diag x v) = diag (revRows K s x) (revRows K s v) := rfl

/-- The fifth-to-sixth reverse pair of grades gains two full dimensions
when the first reverse seed vanishes. -/
theorem primitiveBack_five_finrank (strict : ∀ i j, i ≤ j → A i j = 0)
    (ho : HasOrder p A b) (hp : 12 ≤ p) (live : b (Fin.last s) ≠ 0)
    (first : firstSeed A b = 0) : 6 ≤ finrank K (primitiveBack A b 5) := by
  classical
  let R := revRows K (s+1)
  let D₅ := primitiveBack A b 4
  let D₆ := primitiveBack A b 5
  let U := D₅.map R.toLinearMap
  let V := D₆.map R.toLinearMap
  let E (k : Fin 7) := R (weightedRead A b k.val)
  let x := R (reflectedClock A)
  have inc : U ≤ V := Submodule.map_mono (adjointFlag_le_succ (monomialCredit A b) 4)
  have orig : ∀ u ∈ U, u 0 = 0 := by
    rintro _ ⟨v,hv,rfl⟩
    change v ((0 : Fin (s+1)).rev) = 0
    rw [Fin.rev_zero]
    exact mem_tailZero.mp ((literal_lastActive live).primitiveBack_tail strict first 4 hv) _ le_rfl
  have anchor (k : Fin 7) : E k 0 = if k = 0 then 1 else 0 := by
    change weightedRead A b k.val ((0 : Fin (s+1)).rev) = _
    rw [Fin.rev_zero, weightedRead_at_last strict live first]
    by_cases e : k = 0
    · subst k; simp
    · have ne : k.val ≠ 0 := fun h => e (Fin.ext h)
      simp [e,ne]
  have sep (a : Fin 7 → K) (h : Fintype.linearCombination K E a ∈ U) : a = 0 := by
    let w := Fintype.linearCombination K (fun k : Fin 7 => weightedRead A b k.val) a
    have eq : R w = Fintype.linearCombination K E a := by
      change R (∑ k, a k • weightedRead A b k.val) = ∑ k, a k • E k
      simp only [map_sum, map_smul, E]
    rw [←eq] at h
    obtain ⟨v,hv,ev⟩ := h
    apply reflectedBand_sep strict ho hp live first a
    change w ∈ D₅
    rw [← R.injective ev]
    exact hv
  have Tc : U ≤ V.comap (revOp A) := by
    rintro _ ⟨v,hv,rfl⟩
    change revOp A (R v) ∈ V
    rw [revOp_rev]
    exact Submodule.mem_map_of_mem
      (adjointFlag_transpose (monomialCredit A b) 4 (Submodule.mem_map_of_mem hv))
  have Cc : U ≤ V.comap (diag x) := by
    rintro _ ⟨v,hv,rfl⟩
    change diag (R (reflectedClock A)) (R v) ∈ V
    rw [←revRows_diag]
    exact Submodule.mem_map_of_mem
      (adjointFlag_clock (monomialCredit A b) 4 (Submodule.mem_map_of_mem hv))
  have cl (k : Fin 6) : ((k.val+1 : ℕ) : K) • E k.succ = diag x (E k.castSucc) := by
    change ((k.val+1 : ℕ) : K) • R (weightedRead A b (k.val+1)) =
      diag (R (reflectedClock A)) (R (weightedRead A b k.val))
    rw [←map_smul, ←revRows_diag, weightedRead_clock ho _ (by have := k.isLt; omega)]
  have pr (k : Fin 6) : E k.succ - revOp A (E k.castSucc) ∈ V := by
    change R (weightedRead A b (k.val+1)) - revOp A (R (weightedRead A b k.val)) ∈ V
    rw [revOp_rev, ←map_sub, weightedRead_primitive ho _ (by have := k.isLt; omega)]
    exact Submodule.mem_map_of_mem (D₆.smul_mem _ (adjointFlag_credit (monomialCredit A b) 4
      (monomial_mem_credit 4 k.val (by have := k.isLt; omega))))
  obtain ⟨Q⟩ := Chronological.compressedBand_exists U V inc orig (revOp A)
    (revOp_strict strict) x E anchor sep Tc Cc cl pr
  have rU : finrank K U = finrank K D₅ := R.finrank_map_eq _
  have rV : finrank K V = finrank K D₆ := R.finrank_map_eq _
  have r₅ : 4 ≤ finrank K D₅ := by
    have h := primitiveBack_interval strict ho 0 4 (by omega)
    change finrank K (primitiveBack A b 0) + 4 ≤ finrank K (primitiveBack A b 4) at h
    change 4 ≤ finrank K (primitiveBack A b 4)
    omega
  by_contra! no
  have small : finrank K Q.W ≤ 1 := Q.rank.trans (by
    rw [rV,rU]
    change finrank K D₆ < 6 at no
    omega)
  let P : Chronological.CompressedBand K 6 1 :=
    ⟨Q.h,Q.x,Q.B,Q.W,small,Q.first,Q.independent,Q.strict,Q.clockDefect,Q.primDefect⟩
  obtain ⟨J⟩ := P.exists_raw
  exact J.impossible (fun n hn h7 =>
    (ho.natCast_isUnit (by omega : 0 < n) (by omega : n ≤ p)).ne_zero)

/-- Six annihilating rows in original coordinates at the complementary
grade. No sign condition or assumption on earlier individual weights is
needed. -/
theorem reflected_pure_six (strict : ∀ i j, i ≤ j → A i j = 0)
    (ho : HasOrder p A b) (hp : 12 ≤ p) (live : b (Fin.last s) ≠ 0)
    (first : firstSeed A b = 0) :
    ∃ D6 : Submodule K (Fin (s+1) → K),
      6 ≤ finrank K D6 ∧ D6 ≤ annih (treeSpace A (p-7)) :=
  ⟨primitiveBack A b 5, primitiveBack_five_finrank strict ho hp live first,
    primitiveBack_annih ho (p-7) 5 (by omega)⟩

end
end RKResearch.Certified.Graded.Reverse.BackwardPaid
